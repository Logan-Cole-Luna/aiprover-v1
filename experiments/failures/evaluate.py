"""Measures refute.py against Plausible alone, without model calls.

    evaluate.py conditions OUTPUT                 the benchmark P3
    evaluate.py recorded OUTPUT [--per-run N]     proved and refuted lemmas of recorded runs

Each row of OUTPUT (JSON lines) holds one statement under one arm, with the
time that Lean ran, which excludes waiting for a Lean slot.
"""

import argparse
import itertools
import json
import random
import re
import time
from pathlib import Path

from aiprover_orchestration.lean import checker as lean_checker
from aiprover_orchestration.lean.text import statements_only
from aiprover_orchestration.paths import DEFAULT_LEAN_RELEASE, RESULTS_DIR, workspace_of

from refute import STEPS, Refuter

CONDITIONS = Path(__file__).with_name("verification_conditions.jsonl")
ARMS = {
    "plausible": (("plausible",), "plausible"),
    "plausible_long": (
        ("plausible",),
        "plausible (config := { numInst := 20000, numRetries := 100 })",
    ),
    "refute": (STEPS, "plausible"),
}


class LeanClock:
    """The seconds that Lean has run, as `time.monotonic` for a Refuter."""

    def __init__(self):
        self.seconds, self.run = 0.0, lean_checker.communicate
        lean_checker.communicate = self.timed

    def timed(self, *arguments):
        started = time.monotonic()
        try:
            return self.run(*arguments)
        finally:
            self.seconds += time.monotonic() - started

    def __call__(self) -> float:
        return self.seconds


def conditions() -> list[dict]:
    """The programs of P3, each with its statements."""
    rows = [json.loads(line) for line in CONDITIONS.read_text().splitlines()]
    return [
        {
            "source": program,
            "release": DEFAULT_LEAN_RELEASE,
            "definitions": group[0]["definitions"],
            "statements": {row["name"]: row["statement"] for row in group},
            "truth": {row["name"]: row["truth"] for row in group},
        }
        for program, rows_of in itertools.groupby(rows, lambda row: row["program"])
        for group in [list(rows_of)]
    ]


def recorded(per_run: int, seed: int) -> list[dict]:
    """At most `per_run` proved lemmas of each recorded run, and every
    lemma that a run refuted, with the definitions of its last check."""
    chosen, generator = [], random.Random(seed)
    for path in sorted(RESULTS_DIR.glob("*/trace.json")):
        if path.parent.name.startswith("imported_"):
            continue
        trace = json.loads(path.read_text())
        steps = trace["steps"]
        proved = {s["lemma"] for s in steps if s.get("event") == "lemma_proved"}
        refuted = {s["lemma"] for s in steps if s.get("action") == "refute"}
        source = {
            s["lemma"]: s["source"]
            for s in steps
            if s.get("kind") == "lean_check" and s.get("source")
            and stated(s.get("lemma")).search(s["source"])
        }
        names = sorted((proved - refuted) & source.keys())
        names = generator.sample(names, min(per_run, len(names)))
        toolchain = (trace.get("lean_environment") or {}).get("toolchain", "")
        for name in [*names, *sorted(refuted & source.keys())]:
            before, after = stated(name).split(source[name], maxsplit=1)
            statement = statements_only(f"theorem {name}{after}")
            chosen.append({
                "source": path.parent.name,
                "release": toolchain.rpartition(":")[2] or DEFAULT_LEAN_RELEASE,
                "definitions": definitions_before(before),
                "statements": {name: statement.split(":= by sorry")[0].rstrip()},
                "truth": {name: name not in refuted},
            })
    return chosen


def stated(name: str) -> re.Pattern:
    return re.compile(rf"\ntheorem {re.escape(name or '')}(?![\w.'])")


def definitions_before(before: str) -> str:
    """The definitions before a lemma, without imports and theorems."""
    lines = statements_only(before, "").splitlines()
    return "\n".join(line for line in lines if not line.startswith("import "))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("set", choices=("conditions", "recorded"))
    parser.add_argument("output", type=Path)
    parser.add_argument("--per-run", type=int, default=2)
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--arms", default="plausible,refute")
    options = parser.parse_args()
    groups = (
        conditions() if options.set == "conditions"
        else recorded(options.per_run, options.seed)
    )
    done = set()  # an interrupted evaluation continues
    if options.output.exists():
        rows = map(json.loads, options.output.read_text().splitlines())
        done = {(row["arm"], row["name"]) for row in rows}
    clock = LeanClock()
    with options.output.open("a") as output:
        for number, group in enumerate(groups):
            checker = lean_checker.LeanChecker(workspace_of(group["release"]), 1)
            for arm in options.arms.split(","):
                if all((arm, name) in done for name in group["statements"]):
                    continue
                steps, plausible = ARMS[arm]
                scratch = options.output.with_suffix("") / f"{number}_{arm}"
                outcomes = Refuter(checker, scratch, clock, steps, plausible).refute(
                    group["definitions"], group["statements"]
                )
                for name, outcome in outcomes.items():
                    failure = outcome.failure
                    output.write(json.dumps({
                        "set": options.set, "arm": arm, "source": group["source"],
                        "name": name, "truth": group["truth"][name],
                        "refuted": bool(failure), "step": outcome.step,
                        "untested": outcome.untested, "rejected": outcome.rejected,
                        "seconds": round(outcome.seconds, 1), "value": outcome.value,
                        "witness": failure.witness if failure else {},
                    }, ensure_ascii=False) + "\n")
                output.flush()


if __name__ == "__main__":
    main()
