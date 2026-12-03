"""Second pass: AIProver text recorded after the event (job logged when it ends) or in its Lean checks."""

import collections
import glob
import json
import re

rows = json.load(open("experiments/cti/premise_out/rows.json"))
norm = lambda t: re.sub(r"\s+", "", re.sub(r"--.*|/-[\s\S]*?-/", "", t or ""))
for i, x in enumerate(rows, 1):
    if x["provenance"] != "not found":
        continue
    d = json.load(open(f"aiprover-results/results/{x['run']}/trace.json"))["steps"]
    at = next(j for j, s in enumerate(d) if s.get("event") in ("lemma_proved", "lemma_reused") and s.get("lemma") == x["name"])
    proof = norm(d[at].get("proof")).removeprefix("by")
    after = any(proof in norm(y.get("lean")) for s in d if s.get("backend") == "aiprover" and isinstance(s.get("samples"), list)
                for y in s["samples"])
    start = max((j for j, s in enumerate(d[:at]) if s.get("event") == "aiprover_job_started" and s.get("lemma") == x["name"]), default=0)
    checked = any(proof in norm(s.get("source")) for s in d[start:at] if s.get("kind") == "lean_check")
    print(i, x["name"], "primary" if x["primary"] else "secondary", "sample_any_time", after, "lean_check_since_job", checked)
t = open(glob.glob("experiments/cti/premise_out/052_*")[0]).read()
print("=== 52"); print(t.split("## winning proof\n")[1].split("## last failed")[0][:2500])
