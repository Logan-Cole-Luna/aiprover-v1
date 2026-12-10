"""Idea 5's rebuilt goals that closed by tactics or exact? vs the closer on the real file."""
import json, collections
from experiments.obstruction import mine
tri = json.load(open("experiments/obstruction/triage.json"))
clusters = json.load(open("experiments/obstruction/clusters_85.json"))
verdict = {int(k): v for k, v in tri["clusters"].items()}
R = {(r["problem"], r["lemma"]): r for r in json.load(open("experiments/closer/work/records_v2.json"))}
rows = collections.Counter(); ex = []
for n, v in verdict.items():
    if not v.startswith("closed"):
        continue
    for g in clusters[n - 1]["goals"]:
        r = R.get((g["problem"], g["lemma"]))
        out = r["outcome"] if r else "not in population"
        rows[v, out] += 1
print(dict(rows))
