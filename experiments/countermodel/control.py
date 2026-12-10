"""Positive control: break goals known to be true and count how often the finder notices."""

import collections
import json

from aiprover_orchestration.lean.checker import LeanChecker
from aiprover_orchestration.paths import WORKSPACE
from experiments.countermodel.pipeline import OUT, probes, verdicts
from experiments.obstruction import triage

closed = {int(n) for n, v in json.load(open("experiments/obstruction/triage.json"))["clusters"].items() if v.startswith("closed by tactics")}
clusters = json.load(open("experiments/obstruction/clusters_85.json"))
goals = triage.full_goals()
MUTATIONS = [("≠", "="), ("≤", "<"), (" < ", " > "), (" = ", " ≠ "), ("≥", ">")]
checker = LeanChecker(WORKSPACE, 1, 300)
tally, n = collections.Counter(), 0
for c in sorted(closed):
    for g in [goals[x["lemma"], x["target"]] for x in clusters[c - 1]["goals"] if (x["lemma"], x["target"]) in goals][:3]:
        context, target, setting = g
        for old, new in MUTATIONS:
            if old in target:
                break
        else:
            continue
        n += 1
        head = "" if setting.startswith("import") else "import Mathlib\nset_option autoImplicit false\n\n"
        text, ranges = probes(head + setting, [(context, target.replace(old, new, 1))], "try dsimp only\n  plausible")
        r = checker.check_text(text, OUT / f"control_{n}.lean")
        tally[verdicts(r, ranges)[0][0]] += 1
        print(c, old, "->", new, verdicts(r, ranges)[0][0], "::", target[:70], flush=True)
print("mutants", n, dict(tally))
