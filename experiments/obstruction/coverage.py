"""Where residual goals can be had for free: stored errors and session tool results."""

import collections
import re

from common import failures

F = failures()
print("failed lemmas", len(F), "problems", len({k[0] for k in F}), "samples", sum(len(r["samples"]) for r in F.values()))
have = collections.defaultdict(set)
status = collections.Counter()
roles = collections.Counter()
example = None
for k, r in F.items():
    for x in r["samples"]:
        status[x["status"]] += 1
        stored = str(x.get("check")) + str(x.get("problems"))
        if "⊢" in stored:
            have["stored error text"].add(k)
        for t in x.get("session") or []:
            if isinstance(t, dict):
                roles[t.get("role")] += 1
                if t.get("role") != "assistant" and t.get("role") != "user" and "⊢" in str(t):
                    have["session tool results"].add(k)
                    example = example or t
        if re.search(r"\bsorry\b", x.get("lean") or ""):
            have["has a file with sorry (replayable)"].add(k)
print("status", status)
print("session roles", roles)
for name, keys in have.items():
    print(f"{name}: {len(keys)} lemmas, {len({k[0] for k in keys})} problems")
free = have["stored error text"] | have["session tool results"]
print("free goal text, either source:", len(free), f"({len(free)/len(F):.0%})")
print("example tool entry:", str(example)[:900])
