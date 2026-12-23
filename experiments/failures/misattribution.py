"""Failed Lean checks of the recorded runs that the environment caused, and
what they cost. No model is called, and no trace is changed.

    python -m experiments.failures.misattribution count
    python -m experiments.failures.misattribution rerun [--limit S] [--control N]
    python -m experiments.failures.misattribution downstream

`count` classifies every failed `lean_check` by its error. `rerun` elaborates
each environment failure, and a seeded sample of ordinary ones as a control,
alone: proofs of the context are replaced by `sorry`, and each case runs in its
own process under `temp/failure_guided/capped 10`, so that a case ended by the
memory cap is recorded as "memory". `downstream` follows each recovered lemma
through the rest of its run.
"""

import argparse
import collections
import json
import random
import re
import resource
import subprocess
import sys
from pathlib import Path

from aiprover_orchestration.lean import checker as lean_checker
from aiprover_orchestration.lean.checker import LeanChecker, sorry_after
from aiprover_orchestration.lean.text import split_declarations, statements_only, strip_comments
from aiprover_orchestration.paths import RELEASES_DIR, UNNAMED_LEAN_RELEASE

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "temp" / "failure_guided" / "misattribution"
CAPPED = ROOT / "temp" / "failure_guided" / "capped"
COPY = "imported_"
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
CLASSES = (
    ("timeout", r"Lean timed out after"),
    ("memory", r"bad_alloc|out of memory|exited with code (134|137|139|143)"),
    ("infrastructure", r"no Lean slot free|run is terminating|object file .* does not exist"
                       r"|unknown module prefix|failed to create thread"),
    ("heartbeats", r"\(deterministic\) timeout"),
)


ORDINARY = ("ordinary", "heartbeats")


def classify(errors: list[str]) -> str:
    text = " ".join(errors)
    return next((name for name, sign in CLASSES if re.search(sign, text)), "ordinary")


def traces() -> dict[str, dict]:
    """Every run, without the imported copy of a run that is present."""
    names = {p.parent.name for p in ROOT.glob("results/*/trace.json")}
    return {
        name: json.loads((ROOT / "results" / name / "trace.json").read_text())
        for name in sorted(names)
        if not (name.startswith(COPY) and name[len(COPY):] in names)
    }


def release(trace: dict) -> str:
    toolchain = (trace.get("lean_environment") or {}).get("toolchain", "")
    return toolchain.rpartition(":")[2] or UNNAMED_LEAN_RELEASE


def failures(runs: dict[str, dict]) -> list[dict]:
    rows = []
    for run, trace in runs.items():
        checks = [s for s in trace["steps"] if s["kind"] == "lean_check"]
        for step in checks:
            if not step["ok"]:
                rows.append(dict(
                    run=run, index=step["index"], label=step["label"],
                    lemma=step.get("lemma"), stage=step["stage"],
                    kind=classify(step.get("errors") or []),
                    seconds=step.get("seconds"), release=release(trace),
                ))
    return rows


def rebuild(source: str, library: str, lemma: str | None) -> tuple[str, int]:
    """The check alone, and the first line of its own code. For a lemma, the
    context shared with the run's first check, and the stubs before the lemma,
    become statements; `#print axioms` is appended. Other checks are kept."""
    if not lemma:
        return source, 1
    n = next((i for i, (a, b) in enumerate(zip(source, library)) if a != b),
             min(len(source), len(library)))
    cut = max(source.rfind("\n\n", 0, n + 2), source.rfind("sorry") + 5)
    context = statements_only(source[:cut]).rstrip() + "\n\n"
    return context + source[cut:] + f"\n\n#print axioms {lemma}\n", context.count("\n") + 1


def picks(runs: dict[str, dict], controls: int, seed: int = 0) -> list[dict]:
    rows = failures(runs)
    environment = [r for r in rows if r["kind"] not in ORDINARY]
    ordinary = [r for r in rows if r["kind"] in ORDINARY]
    return environment + random.Random(seed).sample(ordinary, controls)


def gates(runs: dict[str, dict]) -> list[dict]:
    """AIProver samples whose answer failed the gate by its compile timeout."""
    return [dict(run=run, index=s["index"], sample=x["sample"], lemma=s["lemma"],
                 kind="gate timeout", release=release(trace))
            for run, trace in runs.items() for s in trace["steps"] if s["kind"] == "model_call"
            for x in s.get("samples") or []
            if "timed out" in str((x.get("check") or {}).get("diagnostics", ""))]


def one(run: str, index: int, limit: int, sample: int | None = None) -> dict:
    trace = json.loads((ROOT / "results" / run / "trace.json").read_text())
    if sample is None:
        checks = [s for s in trace["steps"] if s["kind"] == "lean_check"]
        step = next(s for s in checks if s["index"] == index)
        lemma = step.get("lemma")
        text, first_line = rebuild(step["source"], checks[0]["source"], lemma)
    else:
        # The answer is a whole file; stubs it holds count through the axioms.
        step = next(s for s in trace["steps"] if s["index"] == index)
        answer = next(x for x in step["samples"] if x["sample"] == sample)
        lemma, first_line = step["lemma"], 10**9
        text = answer["lean"] + f"\n\n#print axioms {lemma}\n"
        index = f"{index}_s{sample}"
    # Where the sandbox's address limit prevents Lean from creating threads,
    # the memory cap of `capped` bounds the process instead.
    lean_checker.lean_address_megabytes = lambda share=0: 1 << 20
    checker = LeanChecker(RELEASES_DIR / release(trace) / "workspace")
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    result = checker.check_text(text, OUT / "files" / f"{run}_{index}.lean", limit)
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    cpu = after.ru_utime + after.ru_stime - before.ru_utime - before.ru_stime
    axioms = result.axioms.get(lemma) if lemma else None
    clean = (result.ok and not sorry_after(result, first_line)
             and (lemma is None or (axioms is not None and set(axioms) <= STANDARD_AXIOMS)))
    outcome = ("ok" if result.ok else "timeout" if result.timed_out
               else classify(result.errors) if classify(result.errors) in ("memory", "infrastructure")
               else "error")
    return dict(outcome=outcome, clean=clean, cpu=round(cpu, 1),
                peak_mb=round(after.ru_maxrss / 1024), axioms=axioms,
                error=result.error_report(300) if not result.ok else "")


def rerun(limit: int, count: int):
    """Each case in its own capped process; resumes from rerun.jsonl."""
    path = OUT / "rerun.jsonl"
    old = [json.loads(line) for line in path.open()] if path.exists() else []
    # A case whose rerun the environment ended is run again; the last record counts.
    done = {(r["run"], r["index"]) for r in old if r["outcome"] != "infrastructure"}
    samples = {(r["run"], r["index"], r.get("sample")) for r in old}
    controls = {(r["run"], r["index"]) for r in old if r["kind"] in ORDINARY}
    runs = traces()
    # The controls drawn first stay the controls when the classes change.
    rows = picks(runs, count)
    if old:
        drawn = [r for r in failures(runs)
                 if (r["run"], r["index"]) in controls and r["kind"] in ORDINARY]
        rows = [r for r in rows if r["kind"] not in ORDINARY] + drawn
    for row in rows + gates(runs):
        if "sample" not in row and (row["run"], row["index"]) in done:
            continue
        command = [str(CAPPED), "10", sys.executable, "-m", __spec__.name,
                   "one", row["run"], str(row["index"]), "--limit", str(limit)]
        if "sample" in row:
            if (row["run"], row["index"], row["sample"]) in samples:
                continue
            command += ["--sample", str(row["sample"])]
        ran = subprocess.run(command, cwd=ROOT, capture_output=True, text=True)
        lines = ran.stdout.strip().splitlines()
        result = (json.loads(lines[-1]) if ran.returncode == 0 and lines else
                  dict(outcome="memory" if ran.returncode in (137, 143, -9, -15) else "crash",
                       clean=False, exit=ran.returncode, error=ran.stderr[-300:]))
        with path.open("a") as out:
            out.write(json.dumps(dict(row, **result)) + "\n")
        print(row["run"], row["index"], row["kind"], result["outcome"], result.get("cpu"), flush=True)


def recovered(row: dict) -> bool:
    """Elaborated without error, with the lemma's own proof free of `sorry`
    and of nonstandard axioms. As in the run's own check, `sorryAx` may enter
    through the stubs of the other lemmas."""
    if row["outcome"] != "ok" or not set(row.get("axioms") or []) <= STANDARD_AXIOMS | {"sorryAx"}:
        return False
    text = (OUT / "files" / f"{row['run']}_{row['index']}.lean").read_text()
    own = block(text, row["lemma"])
    return own is not None and not re.search(r"\bsorry\b", own)


def block(source: str, name: str) -> str | None:
    """The declaration `name` of `source`, without comments and spacing."""
    found = [b for _, n, b in split_declarations(strip_comments(source)) if n == name]
    return re.sub(r"\s+", " ", found[-1]).strip() if found else None


def downstream():
    """For each recovered lemma check: what the run did with the lemma after it,
    and the model cost, Lean time, and wall time it spent on it."""
    runs = traces()
    rows = [r for r in map(json.loads, (OUT / "rerun.jsonl").open())
            if r["kind"] not in ORDINARY and recovered(r) and r["lemma"] and "sample" not in r]
    report = []
    for row in rows:
        steps = runs[row["run"]]["steps"]
        at = next(s for s in steps if s["index"] == row["index"])
        lemma, later = row["lemma"], [s for s in steps if s["index"] > row["index"]]
        # A call is recorded when it ends; only calls that start after the failure count.
        mine = [s for s in later if (s.get("lemma") == lemma
                                     or lemma in str(s.get("label", "")).split("/"))
                and s["elapsed_seconds"] - (s.get("seconds") or 0) >= at["elapsed_seconds"]]
        events = collections.Counter(s.get("event") for s in later if s["kind"] == "decision"
                                     and s.get("lemma") == lemma)
        replans = sum(1 for s in later if s.get("event") == "replan" and lemma in str(s.get("failed")))
        proved = next((s for s in later if s.get("lemma") == lemma
                       and s.get("event") in ("lemma_proved", "lemma_reused")), None)
        passed = next((s for s in later if s.get("lemma") == lemma
                       and s["kind"] == "lean_check" and s["ok"]), None)
        report.append(dict(
            run=row["run"], index=row["index"], lemma=lemma, kind=row["kind"], cpu=row["cpu"],
            recorded_seconds=at.get("seconds"), events=dict(events), replans=replans,
            cost_usd=round(sum(s.get("cost_usd") or 0 for s in mine if s["kind"] == "model_call"), 2),
            model_calls=sum(s["kind"] == "model_call" for s in mine),
            model_seconds=round(sum(s.get("seconds") or 0 for s in mine if s["kind"] == "model_call")),
            lean_seconds=round(sum(s.get("seconds") or 0 for s in mine if s["kind"] == "lean_check")),
            same_proof=passed and block(passed["source"], lemma) == block(at["source"], lemma),
            wall_to_proof=round(proved["elapsed_seconds"] - at["elapsed_seconds"]) if proved else None,
        ))
    (OUT / "downstream.json").write_text(json.dumps(report, indent=1))
    for r in report:
        print(json.dumps(r))


def count():
    runs = traces()
    rows = failures(runs)
    (OUT / "failures.jsonl").write_text("".join(json.dumps(r) + "\n" for r in rows))
    by_run = collections.defaultdict(collections.Counter)
    for r in rows:
        by_run[r["run"]][r["kind"]] += 1
    for run, kinds in by_run.items():
        if set(kinds) - set(ORDINARY):
            print(run, dict(kinds))
    checks = sum(s["kind"] == "lean_check" for t in runs.values() for s in t["steps"])
    print(len(runs), "runs,", checks, "checks,", len(rows), "failed:",
          dict(collections.Counter(r["kind"] for r in rows)))
    samples = collections.Counter(
        (x.get("status"), x.get("ending")) for t in runs.values() for s in t["steps"]
        if s["kind"] == "model_call" for x in s.get("samples") or [])
    gate = sum("timed out" in str((x.get("check") or {}).get("diagnostics", ""))
               for t in runs.values() for s in t["steps"] if s["kind"] == "model_call"
               for x in s.get("samples") or [])
    limited = sum(bool(s.get("error")) and "limit" in str(s["error"])
                  for t in runs.values() for s in t["steps"] if s["kind"] == "model_call")
    print("samples", sum(samples.values()), dict(samples.most_common()))
    print("sample checks timed out", gate, "; model calls ended by a usage limit", limited)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("command", choices=["count", "rerun", "one", "downstream"])
    parser.add_argument("run", nargs="?")
    parser.add_argument("index", nargs="?", type=int)
    parser.add_argument("--limit", type=int, default=900)
    parser.add_argument("--control", type=int, default=40)
    parser.add_argument("--sample", type=int)
    args = parser.parse_args()
    OUT.mkdir(parents=True, exist_ok=True)
    if args.command == "one":
        print(json.dumps(one(args.run, args.index, args.limit, args.sample)))
    elif args.command == "rerun":
        rerun(args.limit, args.control)
    else:
        globals()[args.command]()
