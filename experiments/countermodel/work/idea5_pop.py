import ast, json, re
from experiments.obstruction import mine
own = {tuple(k) for k in json.load(open("experiments/countermodel/own_strict.json"))}
old = json.load(open("experiments/obstruction/clusters_85.json"))[:30]
gone, small = [], []
for n, c in enumerate(old, 1):
    all_ = {(g["problem"], g["lemma"]) for g in c["goals"]}
    left = all_ - own
    if len(left) < len(all_):
        gone.append((n, len(all_), len(left)))
    if len(left) < 3:
        small.append(n)
print("top-30 clusters losing lemmas (n, before, after):", gone)
print("falling below 3 lemmas:", small)
F, items, covered = mine.collect()
keys = [k for k in F if k not in own]
kept = [i for i in items if (i["problem"], i["lemma"]) not in own]
print(f"population {len(keys)}, with goals {len({k for k in covered if k not in own})}, clusters>=3: "
      f"{sum(mine.support(c)[0] >= 3 for c in mine.cluster(kept, 0.85))}")
