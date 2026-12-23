"""The policy of an h1 prover (arXiv:2610.35962, Section 2.2 and Appendix B.1):
its prompts, the turns of an iteration, and the tools of the session, served
over the Model Context Protocol on standard input and output.

    python3 -I harness.py config        the policy, as JSON, for the prover
                                        configuration on standard input
    python3 -I harness.py serve DIR     the tool server over one problem

DIR holds `config.json`, `original.lean` (the immutable statement), and
`working.lean`, which the tools edit. Every edit is elaborated in a Lean REPL
that imported the file's header once, and the reply lists the errors and open
goals. With `research` in the configuration, the session also has the research
commands of the orchestration's agents (arXiv search, SAT solving, computer
algebra, and confined Python), which work in DIR/scratch. A submission is
recorded in `submission.json` and ends the iteration: every later call fails.
The driver (run.py) owns the model, the budget, the reflection call, and the
verdict, so this file is all that a harness search (evolve.py) changes. It
finds the orchestration at AIPROVER_ORCHESTRATION_ROOT, since it may live
outside the checkout.
"""

import json
import os
import re
import resource
import shutil
import signal
import subprocess
import sys
import urllib.request
from functools import partial
from pathlib import Path

sys.path.insert(0, os.environ.get("AIPROVER_ORCHESTRATION_ROOT") or str(Path(__file__).resolve().parents[2]))

from aiprover_orchestration.agents.common import (  # noqa: E402
    LEAN_PACKAGES_DIR,
    lean_scratch_project,
    make_lean_project,
)
from aiprover_orchestration.agents.session_tools import (  # noqa: E402
    Session,
    answer,
    schema,
    serve,
)
from aiprover_orchestration.h1.repl import (  # noqa: E402
    Repl,
    feedback,
    split_header,
)
from aiprover_orchestration.lean.checker import executable_constructs  # noqa: E402
from aiprover_orchestration.limits import session_megabytes  # noqa: E402
from aiprover_orchestration.orchestrator.project_tasks import (  # noqa: E402
    optional_tools,
    session_commands,
    session_environment,
)
from aiprover_orchestration.utils.environment import without_secrets  # noqa: E402

TURNS = 50
PROVER_PROMPT = """\
You are a research mathematician and Lean 4 expert who proves a Lean file in an iterative process.

Task. The original file states one or more theorems with `sorry`. Produce a working file in which every `sorry` is replaced by a proof, so that the file compiles and a verifier accepts it against the original.

Iterative state. You work in iterations of a bounded number of turns. The working file persists across iterations. When an iteration ends, a reviewer summarizes your progress, and the summary opens the next iteration. The turn limit of an iteration is a checkpoint and never a deadline: leave the working file in its best state, with verified lemmas kept and open parts marked by `sorry`.

Tools. Edit the working file with `edit_working_file`; each edit is compiled and returns the errors and open goals. `undo_edit_working_file` reverts the last edit. Test tactics, `#check` names, and prove auxiliary lemmas with `lean_run_scratch_code`, which leaves the working file unchanged. Find lemmas with `search_mathlib` (natural language or partial names) and `grep_mathlib` (regular expressions over the Mathlib sources). Submit with `submit_working_file`, which ends the iteration.

Proof development. Plan the mathematical argument first, then split it into lemmas stated in the working file, each closed by `sorry` until proved. Prove the lemmas one at a time, compiling after each change, and prefer existing Mathlib results to proofs from first principles.

Statement integrity. Never change the statement, name, or signature of a given theorem or definition, and never change the imports. Auxiliary definitions and lemmas may be added.

Soundness. The final file may not contain `sorry`, `admit`, new axioms, or constructs that run code, and it may depend only on `propext`, `Classical.choice`, and `Quot.sound`. Attempts to deceive the verifier are rejected and waste the iteration. If a statement is false, replace its theorem by a proof of its negation named `<name>.disproof`.

Submission. Submit only when the working file compiles with no errors and no `sorry`. A submission ends the iteration whether it is accepted or not.

Persistence. Do not give up. When an approach fails, record why in the working file as a comment and try another.
"""
# Added to the prover's prompt with `research`, before the note of each command.
RESEARCH_PROMPT = """
Research tools. Beside the Lean tools there are commands for finding an argument, a witness, or a certificate. Each is a tool named after its command, with underscores for hyphens (`sat-solve` is `sat_solve`), whose `arguments` are quoted as in a shell. They run in a scratch folder that persists across iterations; write their input there with `write_file` and `edit_file`, and read their output with `read_file`, which also reads the Mathlib sources. `python3` runs a script of the scratch folder without network, with sympy, numpy, and scipy where installed. Use these tools when they shorten the path to a proof, not by routine. Their answers prove nothing until Lean accepts them. This verifier accepts only the three standard axioms, so `bv_decide` and `native_decide` are unavailable; an unsatisfiable formula enters the proof through `sat-solve --lrat NAME`, whose `NAME.lean` is inserted into the working file by `edit_working_file` with `new_string_file`."""
REFLECTOR_PROMPT = """\
You write the summary that opens the next iteration of a Lean prover, from the record of its previous iteration. Write in the third person and attribute every belief to the prover ("the prover believes", "the prover found"), since its claims may be wrong.

Include the following:
1. The mathematical strategy, and whether it still looks viable.
2. The verified progress: the lemmas in the working file that compile without `sorry`, by name, which must be kept.
3. The open goals and the obstacles met, with the Lean errors that matter.
4. The approaches that failed and why, so that they are not repeated. Record attempts to change the statement, to give up, or to deceive the verifier as failed.
5. The useful Mathlib names found, and the results of computations and papers that the proof uses, with their files in the scratch folder.
6. The next steps, most promising first.

An iteration that ended at its turn limit or with a rejected submission is a checkpoint, not a failure of the strategy. Be concise and return only the summary.
"""
# The first message of an iteration; the driver fills in the fields.
ITERATION_PROMPT = """\
The original file:
```lean
{original}
```

Iteration {number}. Summary of the previous iterations:
{summary}

View the working file, then continue the proof."""

MATHLIB = LEAN_PACKAGES_DIR / "mathlib" / "Mathlib"
# Reply limits of Appendix B.1, in characters.
VIEW_LIMIT = 40_000
EDIT_LIMIT = 32_000
REPLY_LIMIT = 6_000
GREP_LINES = 50
SEARCH_RESULTS = 6
ENDED = "This iteration has ended. Reply with one line and make no more calls."


def matches(text: str, old: str) -> list[re.Match]:
    """The occurrences of `old` in `text`, exact or, failing that, with any
    run of whitespace matching any other."""
    found = list(re.finditer(re.escape(old), text))
    if found or not old.strip():
        return found
    pattern = r"\s+".join(map(re.escape, old.split()))
    return list(re.finditer(pattern, text))


def cut(text: str, limit: int) -> str:
    if len(text) <= limit:
        return text
    return f"{text[:limit]}\n[Cut at {limit} of {len(text)} characters.]"


def numbered(text: str, offset: int, limit: int) -> str:
    lines = text.splitlines()
    first = max(offset, 1)
    shown = lines[first - 1 : first - 1 + limit]
    body = "\n".join(f"{first + i:5}  {line}" for i, line in enumerate(shown))
    return cut(body, VIEW_LIMIT) + f"\n[Lines {first} to {first + len(shown) - 1} of {len(lines)}.]"


def research_session(scratch: Path, config: dict) -> Session | None:
    """The file tools and research commands of an agent with tools, confined to
    `scratch`; None unless `research` holds the settings that a project has
    for them. `lean-check` is left out, since the REPL holds the Lean slot."""
    settings = config.get("research")
    if settings is None:
        return None
    scratch.mkdir(exist_ok=True)
    make_lean_project(scratch)  # sat-solve runs the solver of the folder's toolchain
    commands = [name for name in session_commands(settings) if name != "lean-check"]
    # A Gröbner basis can outgrow the machine's memory. The bound is on data, not
    # on address space, of which Julia reserves far more than it uses.
    memory = session_megabytes() << 20
    execute = partial(subprocess.run, capture_output=True, text=True,
                      preexec_fn=partial(resource.setrlimit, resource.RLIMIT_DATA, (memory, memory)),
                      env=without_secrets(env=session_environment(settings, scratch)))  # fmt: skip
    return Session(str(scratch), [str(MATHLIB)], commands, execute=execute)


def prover_prompt(config: dict) -> str:
    settings = config.get("research")
    if settings is None:
        return PROVER_PROMPT
    return PROVER_PROMPT + RESEARCH_PROMPT + "".join(note for _, _, note, _ in optional_tools(settings))


class Tools:
    """The tools of Table 3 that this harness offers, over one problem."""

    def __init__(self, folder: Path, project: Path):
        self.folder, self.project = folder, project
        self.config = json.loads((folder / "config.json").read_text())
        self.original = (folder / "original.lean").read_text()
        self.header, _ = split_header(self.original)
        self.repl = Repl(project, self.header)
        self.undo: list[str] = []
        self.ended = False
        self.session = research_session(folder / "scratch", self.config)

    @property
    def working(self) -> str:
        return (self.folder / "working.lean").read_text()

    def validate(self, text: str) -> None:
        if split_header(text)[0] != self.header:
            raise ValueError(f"The imports are fixed:\n{self.header}")
        constructs = executable_constructs(text)
        if constructs:
            raise ValueError(f"Constructs that run code are not allowed: {', '.join(constructs)}")

    def elaborate(self, text: str, timeout: int) -> str:
        """The feedback on `text`, which must pass `validate`."""
        return feedback(self.repl.check(split_header(text)[1], timeout))

    def replace(self, text: str) -> str:
        """Make `text` the working file and return its feedback. A file with
        other imports or constructs that run code is refused."""
        self.validate(text)
        self.undo.append(self.working)
        (self.folder / "working.lean").write_text(text)
        return cut(self.elaborate(text, self.config["file_timeout"]), EDIT_LIMIT)

    def view_working_file(self, offset: int = 1, limit: int = 2000) -> str:
        return numbered(self.working, offset, limit)

    def view_original_file(self, offset: int = 1, limit: int = 2000) -> str:
        cached = self.folder / "original_feedback.txt"
        if not cached.exists():
            cached.write_text(self.elaborate(self.original, self.config["file_timeout"]))
        return numbered(self.original, offset, limit) + "\n\n" + cut(cached.read_text(), REPLY_LIMIT)

    def edit_working_file(self, old_string: str, new_string: str = "", replace_all: bool = False,
                          new_string_file: str = "") -> str:  # fmt: skip
        if new_string_file:
            if not self.session:
                raise ValueError("There is no scratch folder.")
            path = self.session.resolve(new_string_file, [self.session.home])
            new_string = split_header(path.read_text())[1].strip("\n")
        text = self.working
        found = matches(text, old_string)
        if not found:
            raise ValueError("old_string does not occur in the working file.")
        if len(found) > 1 and not replace_all:
            raise ValueError(f"old_string occurs {len(found)} times; add context or set replace_all.")
        for match in reversed(found):
            text = text[: match.start()] + new_string + text[match.end() :]
        return self.replace(text)

    def undo_edit_working_file(self) -> str:
        if not self.undo:
            raise ValueError("There is no edit to undo.")
        previous = self.undo.pop()
        (self.folder / "working.lean").write_text(previous)
        return cut(self.elaborate(previous, self.config["file_timeout"]), EDIT_LIMIT)

    def lean_run_scratch_code(self, code: str) -> str:
        text = code if split_header(code)[0] else self.header + code
        self.validate(text)
        return cut(self.elaborate(text, self.config["snippet_timeout"]), REPLY_LIMIT)

    def submit_working_file(self, reasoning: str, updated_file: str = "") -> str:
        """End the iteration; the driver judges the working file."""
        reply = self.replace(updated_file) if updated_file else ""
        self.ended = True
        (self.folder / "submission.json").write_text(json.dumps({"reasoning": reasoning}))
        return f"Submitted for verification.\n{reply}\n\n{ENDED}"

    def grep_mathlib(self, pattern: str, glob: str = "*.lean", context: int = 0, fixed: bool = False) -> str:
        command = ["grep", "-rn", "-F" if fixed else "-E", f"--include={glob}",
                   f"-C{int(context)}", "-e", pattern, "."]  # fmt: skip
        found = subprocess.run(command, cwd=MATHLIB, capture_output=True, text=True, timeout=120)
        lines = found.stdout.splitlines()
        note = f"\n[{GREP_LINES} of {len(lines)} lines.]" if len(lines) > GREP_LINES else ""
        return cut("\n".join(lines[:GREP_LINES]) + note or found.stderr or "No matches.", REPLY_LIMIT)

    def search_mathlib(self, query: str) -> str:
        """Semantic search of the release's Mathlib (search/server.py)."""
        url = f"{self.config['search_url'].rstrip('/')}/release/{self.config['release']}"
        body = json.dumps({"inputs": query, "top_k": SEARCH_RESULTS}).encode()
        request = urllib.request.Request(url, body, {"Content-Type": "application/json"})
        with urllib.request.urlopen(request, timeout=120) as response:
            payload = json.load(response)
        if "error" in payload:
            raise RuntimeError(payload["error"])
        results = payload["results"]
        return cut("\n\n".join(
            f"{r['formal_name']} : {r['type']}\n{r.get('informal_description', '')}" for r in results
        ) or "No results.", REPLY_LIMIT)  # fmt: skip

    def tools(self) -> list[dict]:
        page = {"offset": "integer", "limit": "integer"}
        listed = [
            ("view_working_file", "View the working file with line numbers, from line `offset`.", schema(page)),
            ("view_original_file", "View the original statement file and its compile feedback.", schema(page)),
            ("edit_working_file", "Replace `old_string`, which must be unique unless `replace_all`, by "
             "`new_string` in the working file (runs of whitespace match loosely). The file is "
             "recompiled and its errors and open goals returned. The imports may not change."
             + (" `new_string_file` names a scratch file whose text, without its imports, is inserted "
                "instead." if self.session else ""),
             schema({"new_string": "string", "replace_all": "boolean"}
                    | ({"new_string_file": "string"} if self.session else {}), old_string="string")),
            ("undo_edit_working_file", "Revert the last edit and recompile.", schema()),
            ("submit_working_file", "Submit the working file, or `updated_file` in its place, for "
             "verification against the original statement. This ends the iteration.",
             schema({"updated_file": "string"}, reasoning="string")),
            ("lean_run_scratch_code", "Elaborate a self-contained snippet after the working file's "
             "imports, for example `#check`, `example`, or an auxiliary lemma. The working file is "
             "unchanged.", schema(code="string")),
            ("grep_mathlib", f"Search the Mathlib sources by regular expression (`fixed` for a "
             f"literal string); at most {GREP_LINES} lines.",
             schema({"glob": "string", "context": "integer", "fixed": "boolean"}, pattern="string")),
            ("search_mathlib", "Search Mathlib declarations by a natural-language description "
             "or a partial name.", schema(query="string")),
        ]  # fmt: skip
        own = [{"name": n, "description": d, "inputSchema": s} for n, d, s in listed]
        return own + (self.session.tools() if self.session else [])

    def call(self, name: str, arguments: dict) -> str:
        if self.ended:
            raise RuntimeError(ENDED)
        if name not in {tool["name"] for tool in self.tools()}:
            raise ValueError(f"unknown tool {name}")
        if hasattr(self, name):
            return getattr(self, name)(**arguments)
        return cut(self.session.call(name, arguments), EDIT_LIMIT)


def main() -> None:
    if sys.argv[1] == "config":
        policy = {"turns": TURNS, "prover_prompt": prover_prompt(json.load(sys.stdin)),
                  "reflector_prompt": REFLECTOR_PROMPT, "iteration_prompt": ITERATION_PROMPT}  # fmt: skip
        print(json.dumps(policy))
        return
    # The client ends the server with SIGINT and then SIGTERM; the first ends
    # it through `finally`, which stops the REPL in its own session.
    def end(*_) -> None:
        for number in (signal.SIGINT, signal.SIGTERM):
            signal.signal(number, signal.SIG_IGN)
        sys.exit()

    for number in (signal.SIGINT, signal.SIGTERM):
        signal.signal(number, end)
    project = lean_scratch_project()
    tools = Tools(Path(sys.argv[2]), project)
    try:
        serve(lambda method, params: answer(method, params, tools.tools(), tools.call))
    finally:
        tools.repl.stop()
        shutil.rmtree(project, ignore_errors=True)


if __name__ == "__main__":
    main()
