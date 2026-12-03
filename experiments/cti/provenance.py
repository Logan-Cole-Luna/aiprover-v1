"""Where each winning proof came from: matched against every prover sample of that lemma."""

import collections
import json
import re

rows = json.load(open("experiments/cti/premise_out/rows.json"))
norm = lambda t: re.sub(r"\s+", "", re.sub(r"--.*|/-[\s\S]*?-/", "", t or ""))
cache = {}
for x in rows:
    d = cache.setdefault(x["run"], json.load(open(f"aiprover-results/results/{x['run']}/trace.json"))["steps"])
    i = next(i for i, s in enumerate(d) if s.get("event") in ("lemma_proved", "lemma_reused") and s.get("lemma") == x["name"])
    proof = norm(d[i].get("proof"))
    proof = proof[2:] if proof.startswith("by") else proof
    found = set()
    for s in d[:i]:
        if s.get("kind") != "model_call":
            continue
        texts = [(s.get("backend"), str(s.get("response") or ""))]
        texts += [(s.get("backend"), y.get("lean") or "") for y in s.get("samples") or [] if isinstance(y, dict)]
        found |= {b for b, t in texts if proof and proof in norm(t)}
    x["provenance"] = "aiprover" if "aiprover" in found else (sorted(map(str, found))[0] if found else "not found")
json.dump(rows, open("experiments/cti/premise_out/rows.json", "w"), indent=1, ensure_ascii=False)
for label, part in (("all", rows), ("primary", [x for x in rows if x["primary"]])):
    print(label, len(part), collections.Counter(x["provenance"] for x in part))
print([(i, x["name"][:30], x["primary"], x["provenance"]) for i, x in enumerate(rows, 1) if x["provenance"] != "aiprover"])
