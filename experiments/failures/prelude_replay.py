"""Replay recorded lemma checks of a run with its definitions compiled once.

    python3 -m experiments.failures.prelude_replay RUN OUT.jsonl [SAMPLE]

Each lemma check is checked again with the definitions it repeats replaced by `prelude.compiled_header`: every
recorded timeout, and a seeded sample of passing and failing checks.
"""

import json
from collections import Counter
import random
import sys
import time
from pathlib import Path

from aiprover_orchestration.lean import prelude
from aiprover_orchestration.lean.checker import LeanChecker
from aiprover_orchestration.orchestrator.config import FILE_HEADER
from aiprover_orchestration.paths import RESULTS_DIR, TEMP_DIR, workspace_of


def main(run: str, out: str, sample: int = 20) -> None:
    steps = json.loads((RESULTS_DIR / run / "trace.json").read_text())["steps"]
    # The definitions that checks repeat include the setting facts proved
    # after formalization, so they are read from the checks: the text before
    # the first lemma of the first sketch, which ends with a blank line.
    first = [s for s in steps if s.get("event") == "sketch_accepted"][0]["lemmas"][0]
    prefixes = Counter(s["source"][: s["source"].find(first)] for s in steps
                       if s.get("kind") == "lean_check" and first in s.get("source", ""))
    prefix = prefixes.most_common(1)[0][0]
    checks = [s for s in steps if s.get("kind") == "lean_check" and s.get("lemma")
              and s["source"].startswith(prefix + first)]
    definitions = prefix[len(FILE_HEADER):]
    print(f"{len(checks)} checks share {len(prefix)} characters of definitions", flush=True)
    timeouts = [s for s in checks if any("timed out" in e or "143" in e for e in s["errors"])]
    rng = random.Random(0)
    passed = rng.sample([s for s in checks if s["ok"]], sample)
    failed = rng.sample([s for s in checks if not s["ok"] and s not in timeouts], sample // 2)
    workspace = workspace_of(json.loads((RESULTS_DIR / run / "summary.json").read_text())
                             .get("lean_release") or "v4.23.0")
    folder = TEMP_DIR / "prelude_replay" / run
    start = time.time()
    header = prelude.compiled_header(FILE_HEADER, definitions, workspace,
                                     folder / "prelude", 3600)
    print(f"compiled in {time.time() - start:.0f} s: {bool(header)}", flush=True)
    checker = LeanChecker(workspace, 1, 300)
    with open(out, "a") as records:
        for group, chosen in (("timeout", timeouts), ("passed", passed), ("failed", failed)):
            for step in chosen:
                text = header + step["source"][len(prefix):]
                start = time.time()
                result = checker.check_text(text, folder / f"{step['index']}.lean")
                record = {"group": group, "index": step["index"], "label": step["label"],
                          "recorded_ok": step["ok"], "recorded_seconds": step["seconds"],
                          "ok": result.ok, "seconds": round(time.time() - start, 1),
                          "errors": [e[:300] for e in result.errors[:2]]}
                records.write(json.dumps(record) + "\n")
                records.flush()
                print(group, step["label"], step["ok"], "->", result.ok, record["seconds"], flush=True)


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2], *map(int, sys.argv[3:]))
