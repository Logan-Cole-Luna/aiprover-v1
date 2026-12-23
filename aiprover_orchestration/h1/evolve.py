"""Harness evolution for h1: the tree search of HarnessEvolve (AIProver-Training,
rlhevo_training/harness_evolution) over the policy of an h1 prover, with the
model, the budget, and the verdict held fixed by the driver (run.py).

    python -m aiprover_orchestration.h1.evolve CONFIG [--name NAME]

CONFIG is a JSON file such as configs/h1/evolve.json. The memory lies in
results/h1_evolve/<NAME>/ and is HarnessEvolve's: one directory per node,
nested under its parent, with the node's harness.py, its diff, mutation.json,
its evaluation (eval/runs/, the driver's record of every problem), and
STATUS.txt. Round 0 measures h1/harness.py. Each later round selects an
accepted parent (hevo.selection), a headless Claude Code session isolated as
in hevo.mutator writes the child's harness.py and mutation.json, the child
must answer its `config` mode and list its tools, and the driver measures it
on the frozen task set. A child is accepted when its solve rate exceeds the
best in memory by `accept_margin`. Every step is on disk, so a rerun with the
same NAME continues the search.

The harness and the mutator can write to the memory and to a problem's
folder, so neither is trusted: a measurement counts a problem as solved only
when SafeVerify accepts its solution against the dataset's statement, and the
task set and the evidence of decided nodes are hashed (hevo.memory's
integrity snapshot) into a file beside the memory, checked before every
measurement.
"""

import argparse
import json
import os
import random
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from types import SimpleNamespace

from ..agents.claude_cli import ClaudeCLIAgent
from ..agents.common import MAX_USAGE_LIMIT_WAIT_S, _usage_limit_wait_seconds, lean_scratch_project
from ..orchestrator.trace import is_usage_limit
from ..paths import RESULTS_DIR, ROOT, TEMP_DIR, TRAINING_DIR
from .repl import judge
from .run import HARNESS, harness_environment, policy, use_release

sys.path.insert(0, str(TRAINING_DIR / "rlhevo_training" / "harness_evolution"))
from hevo import memory, mutator, render, selection  # noqa: E402
from hevo.io_utils import sha256_text, unified_diff  # noqa: E402

GUIDE = Path(__file__).with_name("mutator.md")
# The trusted sources a mutator reads to learn what a harness may rely on.
REFERENCE = [Path(__file__).with_name("run.py"), Path(__file__).with_name("repl.py"),
             ROOT / "aiprover_orchestration" / "agents" / "session_tools.py"]  # fmt: skip
POLICY_KEYS = {"turns", "prover_prompt", "reflector_prompt", "iteration_prompt"}
TASKS = Path("task_set") / "eval_set.jsonl"  # where hevo.memory's integrity snapshot reads it


def settings(config: dict, root: Path) -> SimpleNamespace:
    """The fields of a HarnessEvolve configuration that its memory, selection,
    and mutator read. The held-out set stands in for the gold, so that a
    session that reads it is flagged."""
    prover = (ROOT / config["prover"]).read_text()
    return SimpleNamespace(
        paths=SimpleNamespace(memory_root=root, gold_root=ROOT / config["held_out"]),
        task_set_fingerprint=sha256_text((root / TASKS).read_text()),
        fitness_fingerprint=sha256_text(prover + str(config["accept_margin"])),
        selection=SimpleNamespace(**config["selection"]),
        mutator=SimpleNamespace(**config["mutator"], oauth_token_file=None),
    )


def initialize(config: dict, root: Path) -> None:
    """The frozen task set, the trusted sources, and the seed node."""
    rows = [json.loads(line) for line in (ROOT / config["dataset"]).read_text().splitlines() if line.strip()]
    rows = random.Random(config["seed"]).sample(rows, config["problems"])
    (root / TASKS).parent.mkdir(parents=True)
    (root / TASKS).write_text("".join(json.dumps(row) + "\n" for row in rows))
    (root / "reference").mkdir()
    for source in REFERENCE + [ROOT / config["prover"]]:
        shutil.copy(source, root / "reference" / source.name)
    cfg = settings(config, root)
    memory.create_node(cfg, parent=None, round_no=0, harness_text=HARNESS.read_text())
    seal(memory.scan(cfg))


def guard(mem: memory.Memory) -> Path:
    return mem.root.with_name(mem.root.name + ".integrity.json")


def seal(mem: memory.Memory) -> None:
    """Record the hashes of the task set and of every decided node."""
    guard(mem).write_text(json.dumps(memory.integrity_snapshot(mem), indent=1))


def verify_seal(mem: memory.Memory) -> None:
    saved, now = json.loads(guard(mem).read_text()), memory.integrity_snapshot(mem)
    changed = [key for key, digest in saved.items() if now.get(key) != digest]
    if changed:
        raise RuntimeError(f"files of the memory changed after they were sealed: {changed}")


def lists_tools(harness: Path, prover: dict) -> str:
    """An error if the tool server of `harness` does not list its tools; it
    starts no Lean."""
    TEMP_DIR.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=TEMP_DIR) as folder:
        statement = "import Mathlib\n\ntheorem two : 1 + 1 = 2 := by\n  sorry\n"
        for name in ("original.lean", "working.lean"):
            Path(folder, name).write_text(statement)
        Path(folder, "config.json").write_text(json.dumps(prover))
        requests = [{"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}},
                    {"jsonrpc": "2.0", "id": 2, "method": "tools/list"}]  # fmt: skip
        served = subprocess.run([sys.executable, "-I", str(harness), "serve", folder],
                                input="".join(json.dumps(r) + "\n" for r in requests), capture_output=True,
                                text=True, env=os.environ | harness_environment(prover), timeout=300)  # fmt: skip
    try:
        if json.loads(served.stdout.splitlines()[-1])["result"]["tools"]:
            return ""
    except (IndexError, KeyError, TypeError, json.JSONDecodeError):
        pass
    return f"`serve` mode listed no tools:\n{served.stderr[-2000:]}"


def refusal(child: memory.Node, parent: memory.Node, prover: dict) -> str:
    """Why `child` cannot be measured, or an empty string."""
    if child.harness_path.read_text() == parent.harness_path.read_text():
        return "the child's harness.py equals its parent's."
    if not (mutator.load_mutation(child.path) or {}).get("slug"):
        return "mutation.json with a `slug` is missing."
    try:
        rules = policy(child.harness_path, prover)
        rules["iteration_prompt"].format(original="", number=1, summary="")
    except (RuntimeError, json.JSONDecodeError, KeyError, IndexError, ValueError) as error:
        return f"`config` mode failed or its iteration_prompt does not format: {error!r}"
    if POLICY_KEYS - set(rules):
        return f"`config` mode lacks {sorted(POLICY_KEYS - set(rules))}."
    return lists_tools(child.harness_path, prover)


def report(node: memory.Node, summary: dict) -> str:
    """Write the evaluation files that HarnessEvolve's tree names: one record
    per problem and a table of them, which is returned."""
    results = summary["results"]
    node.eval_jsonl.write_text("".join(json.dumps(r) + "\n" for r in results))
    rows = "\n".join(f"| {r['id']} | {r['solved']} | {r['iterations']} | {r['cost_usd']:.2f} | {r['error'][:80]} |"
                     for r in results)  # fmt: skip
    table = f"| problem | solved | iterations | cost USD | error |\n|---|---|---|---|---|\n{rows}\n"
    node.eval_report.write_text(f"Records of every problem: {node.eval_dir / 'runs'}\n\n{table}")
    return table


def round_prompt(mem: memory.Memory, parent: memory.Node, child: memory.Node, choice: selection.Selection) -> str:
    return (f"Round {child.round}. Write the child harness at {child.harness_path} (now a copy of its "
            f"parent {parent.harness_path}) and {child.mutation_path}.\n\n"
            f"Parent {parent.name} was selected because {choice.reason}.\n\n"
            f"{render.tree(mem, highlight=parent.name)}\n"
            f"The parent's results:\n\n{parent.eval_report.read_text()}")


def mutate(cfg: SimpleNamespace, prompt: str, child: memory.Node, parent: memory.Node, prover: dict) -> str:
    """Run mutator sessions until the child can be measured; the last refusal
    when none could. A usage limit of the account waits and repeats."""
    child.mutator_dir.mkdir(exist_ok=True)
    empty = child.mutator_dir / "no_plugins"
    empty.mkdir(exist_ok=True)
    attempt, problem = 0, ""
    while attempt < cfg.mutator.max_attempts:
        events = child.mutator_dir / f"events_{attempt + 1}.jsonl"
        argv = mutator._argv(cfg, prompt=prompt, cwd=cfg.paths.memory_root, add_dirs=[cfg.paths.memory_root],
                             empty_plugin_dir=empty, guide=GUIDE.read_text())  # fmt: skip
        with open(events, "w") as output:
            session = subprocess.Popen(argv, cwd=cfg.paths.memory_root, env=mutator._env(cfg), stdout=output,
                                       stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL, start_new_session=True)  # fmt: skip
            try:
                session.wait(timeout=cfg.mutator.timeout)
            except subprocess.TimeoutExpired:
                mutator._kill_group(session)
        try:
            error = ClaudeCLIAgent.session_end(events.read_text()).error
        except json.JSONDecodeError:
            error = ""
        if is_usage_limit(error):
            time.sleep(_usage_limit_wait_seconds(error) or MAX_USAGE_LIMIT_WAIT_S)
            continue
        attempt += 1
        problem = refusal(child, parent, prover)
        if not problem:
            return ""
        prompt += f"\n\nAttempt {attempt} was refused: {problem}\nCorrect the child at the same paths."
    return problem


def measure(config: dict, prover: dict, node: memory.Node) -> dict:
    """The driver's summary of `node` on the task set, in which a problem is
    solved only if SafeVerify accepts its solution against the dataset's
    statement, whatever the problem's folder claims."""
    runs = node.eval_dir / "runs"
    with open(node.eval_dir / "run.log", "a") as log:
        subprocess.run([sys.executable, "-m", "aiprover_orchestration.h1.run", str(ROOT / config["prover"]),
                        str(node.root / TASKS), "--run", str(runs), "--harness", str(node.harness_path)],
                       stdout=log, stderr=subprocess.STDOUT, cwd=ROOT, check=True)  # fmt: skip
    summary = json.loads((runs / "summary.json").read_text())
    rows = [json.loads(line) for line in (ROOT / config["dataset"]).read_text().splitlines() if line.strip()]
    statements = {row["id"]: row["formal_statement"] for row in rows}
    tasks = [json.loads(line)["id"] for line in (node.root / TASKS).read_text().splitlines()]
    results = {r["id"]: r for r in summary["results"]}
    for task in tasks:
        result = results.setdefault(task, {"id": task, "solved": False, "iterations": 0, "cost_usd": 0.0,
                                           "error": "no result"})  # fmt: skip
        solution = runs / task / "solution.lean"
        if result["solved"]:
            project = lean_scratch_project()
            try:
                verdict = judge(statements[task], solution.read_text() if solution.is_file() else "", project, prover)
            finally:
                shutil.rmtree(project, ignore_errors=True)
            result["solved"] = verdict["accepted"]
            if verdict["unavailable"]:
                result["error"] = f"verifier unavailable: {verdict['reason']}"
    summary["results"] = [results[task] for task in tasks]
    summary["problems"], summary["solved"] = len(tasks), sum(results[task]["solved"] for task in tasks)
    return summary


def decide(cfg: SimpleNamespace, config: dict, prover: dict, mem: memory.Memory, node: memory.Node,
           reason: str = "") -> None:  # fmt: skip
    """Measure `node` unless `reason` refuses it, and write its status."""
    parent = mem.get(node.parent_name) if node.parent_name else None
    best = mem.best_fitness()
    common = {"parent_fitness": parent and parent.fitness, "best_at_decision": best,
              "fitness_fingerprint": cfg.fitness_fingerprint}  # fmt: skip
    if reason:
        memory.write_status(node, status=memory.FAILED, fitness=None, evaluated="0", reason=reason, **common)
        return
    verify_seal(mem)
    summary = measure(config, prover, node)
    fitness = summary["solved"] / summary["problems"]
    report(node, summary)
    node.fitness_path.write_text(json.dumps({"fitness": fitness} | summary, indent=1))
    evaluated = f"{summary['solved']}/{summary['problems']} solved, {summary['cost_usd']} USD"
    if any(r["error"].startswith("verifier unavailable") for r in summary["results"]):
        memory.write_status(node, status=memory.INVALID, fitness=None, evaluated=evaluated,
                            reason="the verifier was unavailable on some problem", **common)  # fmt: skip
        return
    accepted = best is None or fitness > best + config["accept_margin"]
    memory.write_status(node, status=memory.ACCEPT if accepted else memory.REJECT, fitness=fitness,
                        evaluated=evaluated, **common)  # fmt: skip


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("config", type=Path)
    parser.add_argument("--name", default="default")
    arguments = parser.parse_args()
    config = json.loads(arguments.config.read_text())
    prover = json.loads((ROOT / config["prover"]).read_text())
    use_release(prover["release"], __spec__.name)
    root = RESULTS_DIR / "h1_evolve" / arguments.name
    if not root.exists():
        initialize(config, root)
    cfg = settings(config, root)
    while True:
        mem = memory.scan(cfg)
        for node in [n for n in mem.all() if n.status == memory.PENDING]:  # left by an interrupted run
            parent = mem.get(node.parent_name) if node.parent_name else None
            decide(cfg, config, prover, mem, node, parent and refusal(node, parent, prover))
            seal(memory.scan(cfg))
            mem = memory.scan(cfg)
        memory.write_index(cfg, mem)
        print(render.tree(mem), flush=True)
        if mem.max_round() >= config["rounds"]:
            break
        number = mem.max_round() + 1
        history = [{"round": n.round, "parent": n.parent_name} for n in mem.all() if n.parent_name]
        recent = sorted((n for n in mem.all() if n.parent_name), key=lambda n: -n.round)
        stagnation = next((i for i, n in enumerate(recent) if n.status == memory.ACCEPT), len(recent))
        choice = selection.select(cfg, mem, round_no=number, stagnation=stagnation, round_history=history)
        parent = choice.parent
        child = memory.create_node(cfg, parent=parent, round_no=number, harness_text=parent.harness_path.read_text())
        reason = mutate(cfg, round_prompt(mem, parent, child, choice), child, parent, prover)
        child.diff_path.write_text(unified_diff(parent.harness_path.read_text(), child.harness_path.read_text(),
                                                old_name=f"a/{parent.name}/harness.py",
                                                new_name=f"b/{child.name}/harness.py"))  # fmt: skip
        memory.write_node_json(cfg, child, parent)
        decide(cfg, config, prover, memory.scan(cfg), child, reason)
        seal(memory.scan(cfg))


if __name__ == "__main__":
    main()
