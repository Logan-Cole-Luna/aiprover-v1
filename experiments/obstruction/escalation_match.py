"""Would a cluster mined from other lemmas have predicted a lemma that escalation added?"""

import glob
import json
import re
import difflib

from experiments.obstruction import mine

clusters = json.load(open("experiments/obstruction/clusters_85.json"))
added = {}
own = mine.own_names(mine.failures())
for f in glob.glob("aiprover-results/results/*/trace.json"):
    d = json.load(open(f))
    uuid = (d.get("problem") or {}).get("uuid")
    for s in d["steps"]:
        texts = []
        if s.get("event") == "lemma_proved":
            texts = [str(s.get("helpers") or "")]
        if s.get("event") == "lemma_handback":
            texts = [str(x) for x in (s.get("new_lemmas") or [])] if isinstance(s.get("new_lemmas"), list) else [str(s.get("new_lemmas") or "")]
        for t in texts:
            for m in re.finditer(r"(?ms)^\s*(?:private )?(?:theorem|lemma)\s+([^\s({\[:]+)(.*?)(?::=|\Z)", t.replace("\\n", "\n")):
                # The conclusion: after the last top-level ':' of the statement.
                depth, cut = 0, None
                for i, ch in enumerate(m[2]):
                    depth += ch in "([{⟨"
                    depth -= ch in ")]}⟩"
                    if ch == ":" and depth == 0 and cut is None:
                        cut = i + 1
                if cut:
                    binders = set()
                    for group in re.findall(r"[({\[]\s*([^:(){}\[\]]+?)\s*:", m[2][:cut]):
                        binders |= set(group.split())
                    added[uuid, m[1]] = (s.get("lemma"), " ".join(m[2][cut:].split()), binders)
for threshold in (0.85, 0.75):
    other, self_ = [], set()
    for (uuid, name), (parent, concl, binders) in added.items():
        shape = mine.shape(binders, concl, own[uuid])
        if len(shape) < 5:
            continue
        for n, c in enumerate(clusters, 1):
            best = max(difflib.SequenceMatcher(None, g["shape"], shape, autojunk=False).ratio() for g in c["goals"])
            if best < threshold:
                continue
            if any(g["lemma"] in (parent, name) for g in c["goals"]):
                self_.add((uuid, name))
            else:
                other.append((round(best, 2), n, name[:45], concl[:80], c["goals"][0]["target"][:80]))
    print(f"ratio>={threshold}: added lemmas {len(added)} | matched by a cluster mined from OTHER lemmas "
          f"{len({h[2] for h in other})} | matched only a cluster containing the parent: {len(self_)}")
for h in sorted(other, reverse=True)[:15]:
    print(h)
