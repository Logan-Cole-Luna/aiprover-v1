import json, sys
from pathlib import Path
from aiprover_orchestration.lean.checker import LeanChecker
from aiprover_orchestration.paths import WORKSPACE
checker = LeanChecker(WORKSPACE, 1, 300)
R = json.load(open("experiments/countermodel/work/records.json"))
for r in R:
    idx = [j for j, g in enumerate(r["goals"]) if g["plausible"] == "passed or gave up"]
    if not r["sampled"] or not idx:
        continue
    path = Path(f"experiments/countermodel/work/L{r['n']}_plausible.lean")
    out = checker.check_file(path).output
    lines = [i + 1 for i, l in enumerate(path.read_text().split("\n")) if l.startswith("set_option maxHeartbeats")]
    import re
    for j in idx:
        a, b = lines[j], lines[j + 1] if j + 1 < len(lines) else 10**9
        msgs = [m for m in re.split(r"\n(?=\S+\.lean:\d+:\d+:)", out) if (x := re.search(r"\.lean:(\d+):", m)) and a <= int(x[1]) < b]
        text = " ".join(msgs)
        kind = "gave up" if "Gave up" in text else "unable to find (passed)" if "Unable to find" in text else "other"
        print(r["n"], r["lemma"], j, kind, "|", text.split("warning:", 1)[-1][:160].replace("\n", " "))
