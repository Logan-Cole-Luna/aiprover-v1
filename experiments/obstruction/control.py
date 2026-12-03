"""Positive control of the escalation matcher: does an added lemma match its own parent's goals?"""

import difflib
import re

from experiments.obstruction import mine

exec(open("experiments/obstruction/escalation_match.py").read().split("for threshold in")[0].split("clusters = json.load")[0])
import glob, json
exec("added = {}" + open("experiments/obstruction/escalation_match.py").read().split("added = {}")[1].split("for threshold in")[0])
_, items, _ = mine.collect()
by = {}
for it in items:
    by.setdefault((it["problem"], it["lemma"]), []).append(it["shape"])
total, best = 0, []
for (uuid, name), (parent, concl, binders) in added.items():
    shape = mine.shape(binders, concl, own[uuid])
    goals = by.get((uuid, parent))
    if goals and len(shape) >= 5:
        total += 1
        best.append(max(difflib.SequenceMatcher(None, g, shape, autojunk=False).ratio() for g in goals))
for t in (0.85, 0.75):
    print(f"self-match at {t}: {sum(b >= t for b in best)} of {total} added lemmas whose parent has mined goals")
