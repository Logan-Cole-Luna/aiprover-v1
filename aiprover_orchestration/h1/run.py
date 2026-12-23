"""h1 (arXiv:2610.35962, Section 2.2): a prover that edits one persistent Lean
file through the tools of a harness (h1/harness.py), in iterations of a bounded
number of model turns. An iteration ends with a submission or at its turn
limit, and either way its working file is judged against the statement:
SafeVerify decides. If the file is rejected, a reflection call summarizes the
iteration, and the summary opens the next one. A problem ends when a file is
accepted, its spend reaches `budget_usd`, or an error of the run stops it: a
failed session or reflection, or a verifier that could not run. A usage limit
of the account is waited out.

    python -m aiprover_orchestration.h1.run CONFIG DATASET [--ids ID,...] [--run NAME] [--harness FILE]

CONFIG is a JSON file such as configs/h1/prover.json, DATASET a JSONL file of
records with `id` and `formal_statement`, and FILE a harness, h1/harness.py by
default. The harness supplies the prompts, the turns, and the tools; this
driver keeps the models, the budget, and the verdict, so that a changed
harness (evolve.py) is measured as the original one is. A problem's record
lies in results/h1/<run>/<id>/ (or <run>/<id>/ for a directory RUN): the
stream of each iteration, its verdict, and the reflections; `state.json` lets
a rerun continue where it stopped.
"""

import argparse
import json
import os
import shutil
import signal
import subprocess
import sys
import time
from datetime import datetime
from pathlib import Path

from ..agents.claude_cli import ClaudeCLIAgent, invoke_once
from ..agents.common import MAX_USAGE_LIMIT_WAIT_S, _usage_limit_wait_seconds, lean_scratch_project
from ..limits import HOSTED
from ..orchestrator.trace import is_usage_limit
from ..paths import RESULTS_DIR, ROOT
from ..utils.environment import without_secrets
from ..utils.processes import run_group
from .repl import judge

HARNESS = Path(__file__).with_name("harness.py")
# Characters of an iteration's record that a reflection reads, and of each
# tool call and result within it.
RECORD_CHARS = 200_000
CALL_CHARS = 3_000
SESSION_SECONDS = 6 * 3600
# Seconds that a session's processes have to end after SIGTERM, in which the
# tool server stops its Lean REPL.
STOP_GRACE_SECONDS = 10


def log(problem: str, message: str) -> None:
    print(f"{datetime.now():%H:%M:%S} {problem}: {message}", flush=True)


def record(stream: str) -> str:
    """An iteration's messages, tool calls, and results as text, its middle
    left out beyond RECORD_CHARS."""
    parts = []
    for line in stream.splitlines():
        try:
            event = json.loads(line)
        except json.JSONDecodeError:
            continue
        content = (event.get("message") or {}).get("content")
        if event.get("type") not in ("assistant", "user") or not isinstance(content, list):
            continue
        for block in content:
            if block.get("type") == "text":
                parts.append(f"Prover: {block['text']}")
            elif block.get("type") == "tool_use":
                call = json.dumps(block.get("input"), ensure_ascii=False)[:CALL_CHARS]
                parts.append(f"Call {block['name'].split('__')[-1]}: {call}")
            elif block.get("type") == "tool_result":
                result = block.get("content")
                if isinstance(result, list):
                    result = "\n".join(item.get("text", "") for item in result)
                parts.append(f"Result: {str(result)[:CALL_CHARS]}")
    text = "\n\n".join(parts)
    if len(text) <= RECORD_CHARS:
        return text
    head = RECORD_CHARS // 4
    return f"{text[:head]}\n\n[... middle of the record left out ...]\n\n{text[head - RECORD_CHARS:]}"


def use_release(release: str, module: str) -> None:
    """Run `module` again under `release` unless it already runs under it,
    since the Lean workspace of paths.py follows the release named at import."""
    if os.environ.get("AIPROVER_LEAN_RELEASE") != release:
        os.execve(sys.executable, [sys.executable, "-m", module, *sys.argv[1:]],
                  os.environ | {"AIPROVER_LEAN_RELEASE": release})  # fmt: skip


def harness_environment(config: dict) -> dict:
    """The interpreter's directory is searched for programs, since the tools
    profile keeps Singular and msolve beside its Python."""
    return {"AIPROVER_LEAN_RELEASE": config["release"], "AIPROVER_ORCHESTRATION_ROOT": str(ROOT),
            "PATH": os.pathsep.join([str(Path(sys.executable).parent), os.environ.get("PATH", "")])}  # fmt: skip


def policy(harness: Path, config: dict) -> dict:
    """The prompts and turns of `harness` (its `config` mode)."""
    output = subprocess.run([sys.executable, "-I", str(harness), "config"], capture_output=True,
                            input=json.dumps(config, default=str), text=True, env=os.environ | harness_environment(config), timeout=120)  # fmt: skip
    if output.returncode:
        raise RuntimeError(f"{harness} config failed:\n{output.stderr[-2000:]}")
    return json.loads(output.stdout)


def verdict_of(folder: Path, problem: dict, config: dict, number: int) -> dict:
    """The verdict on the working file after iteration `number`, against the
    dataset's statement, never against a file that the harness could change.
    It is kept in verdict_NNN.json; one that Lean or the verifier could not
    reach is judged again."""
    path = folder / f"verdict_{number:03}.json"
    if path.exists():
        verdict = json.loads(path.read_text())
        if not verdict["unavailable"]:
            return verdict
    project = lean_scratch_project()
    try:
        verdict = judge(problem["formal_statement"], (folder / "working.lean").read_text(), project, config)
    finally:
        shutil.rmtree(project, ignore_errors=True)
    verdict["forced"] = not (folder / "submission.json").exists()
    path.write_text(json.dumps(verdict, indent=1))
    return verdict


def session(folder: Path, problem: dict, config: dict, state: dict) -> dict:
    """The next iteration, a `claude -p` session with only the harness's tools:
    its cost, turns, error, and the CLI limit that ended it, if any."""
    number = state["iterations"] + 1
    (folder / "submission.json").unlink(missing_ok=True)
    servers = {"h1": {"command": sys.executable, "args": ["-I", str(config["harness"]), "serve", str(folder)],
                      "env": harness_environment(config)}}  # fmt: skip
    (folder / "mcp.json").write_text(json.dumps({"mcpServers": servers}))
    prover, rules = config["prover"], config["policy"]
    left = config["budget_usd"] - state["cost_usd"]
    command = ["claude", "-p", "--model", prover["model"],
               *(["--effort", prover["effort"]] if prover.get("effort") else []),
               "--tools", "", "--setting-sources", "", "--strict-mcp-config",
               "--mcp-config", str(folder / "mcp.json"), "--no-session-persistence",
               "--permission-mode", "dontAsk", "--allowedTools", "mcp__h1",
               "--max-turns", str(rules["turns"]), "--max-budget-usd", f"{left:.2f}",
               "--system-prompt", rules["prover_prompt"],
               "--output-format", "stream-json", "--verbose"]  # fmt: skip
    prompt = rules["iteration_prompt"].format(original=problem["formal_statement"], number=number,
                                              summary=state["summary"] or "This is the first iteration.")  # fmt: skip
    # Each tool call may elaborate the file and verify it, two compilations.
    tool_ms = str(1000 * (3 * config["file_timeout"] + 120))
    env = without_secrets(keep=("ANTHROPIC_", "CLAUDE_")) | {"MCP_TOOL_TIMEOUT": tool_ms, "MCP_TIMEOUT": "120000"}
    stream = folder / f"iteration_{number:03}.jsonl"
    try:
        with HOSTED.slots(1):
            run_group(command, cwd=folder, timeout=SESSION_SECONDS, stdin=prompt, env=env,
                      merge_stderr=True, grace=STOP_GRACE_SECONDS, log=stream)  # fmt: skip
        end = ClaudeCLIAgent.session_end(stream.read_text())
    except subprocess.TimeoutExpired:
        return {"cost_usd": 0.0, "turns": 0, "error": f"the session ran over {SESSION_SECONDS} s", "limit": ""}
    except json.JSONDecodeError:
        return {"cost_usd": 0.0, "turns": 0, "error": stream.read_text()[-2000:] or "no output", "limit": ""}
    return {"cost_usd": end.cost_usd, "turns": end.turns, "error": end.error or "", "limit": end.limit}


def reflect(folder: Path, problem: dict, config: dict, state: dict) -> tuple[str, float, str]:
    """The summary that opens the next iteration, its cost, and the error of
    the call, if any."""
    number = state["iterations"]
    stream = (folder / f"iteration_{number:03}.jsonl").read_text()
    verdict = json.loads((folder / f"verdict_{number:03}.json").read_text())
    how = "at its turn limit" if verdict["forced"] else "with a submission"
    prompt = (f"The original file:\n```lean\n{problem['formal_statement']}\n```\n\n"
              f"Summary before iteration {number}:\n{state['summary'] or 'None.'}\n\n"
              f"Record of iteration {number}:\n{record(stream)}\n\n"
              f"The iteration ended {how}, which the verifier rejected:\n{verdict['reason']}\n\n"
              f"The working file now:\n```lean\n{verdict['file'][:RECORD_CHARS]}\n```")  # fmt: skip
    reflector = config["reflector"]
    with HOSTED.slots(1):
        text, payload, error = invoke_once(prompt, reflector["model"], config["policy"]["reflector_prompt"],
                                           effort=reflector.get("effort", ""))  # fmt: skip
    if not error:
        (folder / f"reflection_{number:03}.md").write_text(text)
    return text, float(payload.get("total_cost_usd") or 0.0), error or ""


def wait_for_reset(problem: dict, error: str) -> None:
    wait = _usage_limit_wait_seconds(error) or MAX_USAGE_LIMIT_WAIT_S
    log(problem["id"], f"usage limit; continuing in {wait / 60:.0f} min")
    time.sleep(wait)


def solve(problem: dict, config: dict, folder: Path) -> dict:
    """Run h1 on `problem` until it is solved, its budget is spent, or an error
    stops it; its state. Each step's result lies on disk (state.json, and the
    stream, verdict, and reflection of every iteration), so that a rerun
    continues with the step that did not finish."""
    folder.mkdir(parents=True, exist_ok=True)
    path = folder / "state.json"
    if path.exists():
        state = json.loads(path.read_text())
    else:
        for name in ("original.lean", "working.lean"):
            (folder / name).write_text(problem["formal_statement"].rstrip() + "\n")
        state = {"id": problem["id"], "iterations": 0, "cost_usd": 0.0, "summary": "",
                 "solved": False, "error": ""}  # fmt: skip
    (folder / "config.json").write_text(json.dumps(config, indent=1, default=str))
    # A rerun retries what stopped an earlier attempt.
    session_error = state["error"] = ""

    def save() -> None:
        path.write_text(json.dumps(state, indent=1))

    try:
        while not state["solved"]:
            number = state["iterations"]
            if number:
                verdict = verdict_of(folder, problem, config, number)
                if verdict["unavailable"]:
                    raise RuntimeError(f"verifier unavailable: {verdict['reason']}")
                state["solved"] = verdict["accepted"]
                log(problem["id"], f"iteration {number}: {'accepted' if verdict['accepted'] else 'rejected'}"
                    f"{' (forced)' if verdict['forced'] else ''}")  # fmt: skip
                if state["solved"]:
                    (folder / "solution.lean").write_text(verdict["file"])
                    break
                if session_error:
                    raise RuntimeError(session_error)
            if state["cost_usd"] >= config["budget_usd"]:
                break
            if number and not (folder / f"reflection_{number:03}.md").exists():
                summary, cost, error = reflect(folder, problem, config, state)
                state["cost_usd"] += cost
                if not error:
                    state["summary"] = summary
                save()
                if is_usage_limit(error):
                    wait_for_reset(problem, error)
                    continue
                if error:
                    raise RuntimeError(f"reflection failed: {error}")
                if state["cost_usd"] >= config["budget_usd"]:
                    break
            end = session(folder, problem, config, state)
            state["cost_usd"] += end["cost_usd"]
            if is_usage_limit(end["error"]) and not (folder / "submission.json").exists():
                save()
                wait_for_reset(problem, end["error"])
                continue
            state["iterations"] = number + 1
            session_error = "" if end["limit"] else end["error"]
            save()
            log(problem["id"], f"iteration {number + 1}: {end['turns']} turns, ${state['cost_usd']:.2f} spent")
    except Exception as error:  # an error of this problem, not of the whole run
        state["error"] = str(error)[-2000:]
        log(problem["id"], f"stopped: {state['error'][:300]}")
    save()
    return state


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("config", type=Path)
    parser.add_argument("dataset", type=Path)
    parser.add_argument("--ids", default="", help="comma-separated problem ids; all by default")
    parser.add_argument("--run", default=datetime.now().strftime("%Y%m%d_%H%M%S"))
    parser.add_argument("--harness", type=Path, default=HARNESS)
    arguments = parser.parse_args()
    # A stopped driver ends its session's process group (utils.processes).
    signal.signal(signal.SIGTERM, lambda *_: sys.exit(143))
    config = json.loads(arguments.config.read_text())
    use_release(config["release"], __spec__.name)
    problems = [json.loads(line) for line in arguments.dataset.read_text().splitlines() if line.strip()]
    wanted = set(filter(None, arguments.ids.split(",")))
    problems = [p for p in problems if not wanted or str(p["id"]) in wanted]
    config["harness"] = arguments.harness.resolve()
    config["policy"] = policy(config["harness"], config)
    run = RESULTS_DIR / "h1" / arguments.run  # an absolute RUN replaces the base
    states = [solve(p, config, run / str(p["id"])) for p in problems]
    summary = {"solved": sum(s["solved"] for s in states), "problems": len(states),
               "cost_usd": round(sum(s["cost_usd"] for s in states), 2),
               "results": [{k: s[k] for k in ("id", "solved", "iterations", "cost_usd", "error")}
                           for s in states]}  # fmt: skip
    (run / "summary.json").write_text(json.dumps(summary, indent=1))
    print(json.dumps(summary, indent=1))


if __name__ == "__main__":
    main()
