"""Provenance again: the proof must lie in the lemma's own body (or a Lean check of the job),
be at least 40 characters without spaces and comments, and not be in a hosted reply when only
a check matches."""

import collections
import glob
import json
import random
import re

from experiments.obstruction import mine

MIN = 40
norm = lambda t: re.sub(r"\s+", "", re.sub(r"--.*|/-[\s\S]*?-/", "", t or ""))


def body(src, name):
    m = re.search(r"(?m)^(?:private )?(?:theorem|lemma)\s+" + re.escape(name) + r"(?![\w'.])", src)
    if not m:
        return ""
    n = re.search(r"(?m)^(?:theorem|lemma|def|end|namespace)\s", src[m.end():])
    return src[m.start(): m.end() + n.start() if n else len(src)]


data = [json.load(open(f)) for f in sorted(glob.glob("aiprover-results/results/*/trace.json"))]
failed = mine.failures()
texts = collections.defaultdict(list)
for d in data:
    uuid = (d.get("problem") or {}).get("uuid")
    for s in d["steps"]:
        if s.get("backend") == "aiprover" and isinstance(s.get("samples"), list):
            texts[uuid, s.get("lemma")] += [norm(body(x.get("lean") or "", s.get("lemma") or "?")) for x in s["samples"]]
proved, own, short = set(), {}, set()
for d in data:
    uuid = (d.get("problem") or {}).get("uuid")
    steps = d["steps"]
    for i, s in enumerate(steps):
        key = uuid, s.get("lemma")
        if s.get("event") not in ("lemma_proved", "lemma_reused") or key not in failed:
            continue
        proved.add(key)
        proof = norm(s.get("proof")).removeprefix("by")
        if len(proof) < MIN:
            short.add(key)
            continue
        if any(proof in t for t in texts[key]):
            own[key] = "sample body"
            continue
        start = max((j for j, t in enumerate(steps[:i]) if t.get("event") == "aiprover_job_started" and t.get("lemma") == key[1]), default=None)
        if start is None:
            continue
        hosted = any(proof in norm(str(t.get("response") or "") + " ".join(str(y.get("lean")) for y in t.get("samples") or [] if isinstance(y, dict)))
                     for t in steps[:i] if t.get("kind") == "model_call" and t.get("backend") != "aiprover")
        if not hosted and any(proof in norm(t.get("source")) for t in steps[start:i] if t.get("kind") == "lean_check"):
            own.setdefault(key, "lean check")
short -= set(own)
print(f"failed {len(failed)}; later proved {len(proved)}; AIProver's own {len(own)} {collections.Counter(own.values())}; "
      f"too short to tell {len(short)}; population {len(failed) - len(own)}")
json.dump(sorted(own, key=str), open("experiments/countermodel/own_strict.json", "w"))
for k in random.Random(1).sample(sorted(own, key=str), 5):
    print("  check", k[1], own[k])
