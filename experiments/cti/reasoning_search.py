"""Search AIProver's reasoning for signs that it found its induction hypothesis too weak."""

import collections
import glob
import json
import re

rows = json.load(open("experiments/cti/premise_out/rows.json"))
own = {(r["uuid"], r["name"]) for i, r in enumerate(rows, 1) if r["provenance"] == "aiprover" or i in (1, 6, 9, 10, 11, 92)}
proved = {(r["uuid"], r["name"]) for r in rows}
IND = r"\binduction'?\s|Nat\.rec\b|strongRec|strong_induction|\.induction_on|[a-z]_induction\b|termination_by|\.recTerm|\w_ind\b"
HIT = re.compile(
    r"(?i)(strengthen\w*|generaliz\w*|stronger (statement|claim|hypothesis|induction|lemma|invariant|version|result)"
    r"|(induction hypothesis|inductive hypothesis|\bIH\b|\bih\b)[^.\n]{0,140}?(weak|insufficient|not (strong|enough|general|suffic|help|apply|usable)|doesn'?t|does not|can'?t|cannot|too |only (for|holds|gives|applies)|wrong|useless)"
    r"|(weak|wrong|bad) induction|too weak|not general enough|more general (statement|claim|form))"
)


def body(src, name):
    m = re.search(r"(?m)^(?:theorem|lemma)\s+" + re.escape(name) + r"(?![\w'.])", src)
    if not m:
        return ""
    n = re.search(r"(?m)^(?:theorem|lemma|def|end|namespace)\s", src[m.end():])
    return re.sub(r"--.*|/-[\s\S]*?-/", "", src[m.start(): m.end() + n.start() if n else len(src)])


L = collections.defaultdict(lambda: {"ok": 0, "ind": 0, "text": [], "reason": 0})
for f in sorted(glob.glob("aiprover-results/results/*/trace.json")):
    d = json.load(open(f))
    uuid = (d.get("problem") or {}).get("uuid")
    for s in d["steps"]:
        if s.get("backend") != "aiprover" or not isinstance(s.get("samples"), list):
            continue
        r = L[uuid, s.get("lemma")]
        for x in s["samples"]:
            r["ok"] += x.get("status") == "verified"
            r["ind"] += bool(re.search(IND, body(x.get("lean") or "", s.get("lemma") or "?")))
            texts = [t.get("reasoning") or "" for t in x.get("reasoning") or [] if isinstance(t, dict)]
            texts += [t.get("text") or "" for t in x.get("session") or [] if isinstance(t, dict) and t.get("role") == "assistant"]
            r["reason"] += any(texts)
            r["text"] += texts

pop = {k: r for k, r in L.items() if r["ind"] and not r["ok"] and k not in own}
print("population", len(pop), "never proved", sum(k not in proved for k in pop), "with text", sum(bool(r["reason"]) for r in pop.values()))
out, hit = [], 0
for n, (k, r) in enumerate(sorted(pop.items(), key=str), 1):
    seen, snippets = set(), []
    for t in r["text"]:
        for m in HIT.finditer(t):
            s = " ".join(t[max(0, m.start() - 170): m.end() + 170].split())
            key = s[150:230]
            if key not in seen:
                seen.add(key)
                snippets.append((m.group(0).lower(), s))
    # Diagnoses first, up-front mentions of generalizing last.
    snippets.sort(key=lambda p: ("weak" not in p[0] and "ih" not in p[0] and "hypothesis" not in p[0] and "wrong" not in p[0], "generaliz" in p[0]))
    hit += bool(snippets)
    out.append(f"\n## L{n} {k[0][:30]} {k[1]} proved_later={k in proved} hits={len(snippets)}\n" + "\n".join(f"- {s}" for _, s in snippets))
    print(f"L{n}", k[1][:55], "hits", len(snippets), "diag", sum(bool(re.search("weak|ih|hypothesis|wrong|general enough", p[0])) for p in snippets), "" if k in proved else "NEVER-PROVED")
open("experiments/cti/premise_out/reasoning_hits.md", "w").write("\n".join(out))
print("lemmas with any hit", hit)
