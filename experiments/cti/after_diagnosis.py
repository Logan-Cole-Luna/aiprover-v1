"""For the confirmed lemmas: did any of the prover's own files then strengthen an induction?"""

import glob
import re

exec(open("experiments/cti/reasoning_search.py").read().split("pop = {")[0])
YES = [4, 16, 23, 24, 28, 30, 38, 43, 44, 46, 50, 53, 60]
exec("pop = {k: r for k, r in L.items() if r['ind'] and not r['ok'] and k not in own}")
keys = [k for k, _ in sorted(pop.items(), key=str)]
files = collections.defaultdict(list)
for f in glob.glob("aiprover-results/results/*/trace.json"):
    d = json.load(open(f))
    for s in d["steps"]:
        if s.get("backend") == "aiprover" and isinstance(s.get("samples"), list):
            files[(d.get("problem") or {}).get("uuid"), s.get("lemma")] += [x.get("lean") or "" for x in s["samples"]]
for n in YES:
    code = [re.sub(r"--.*|/-[\s\S]*?-/", "", t) for t in files[keys[n - 1]]]
    fixed = sum(bool(re.search(r"\bgeneralizing\b|\brevert\b|strong_induction|strongRec|induction[^\n]*\n?[^\n]*∀", t)) for t in code)
    print(f"L{n}", keys[n - 1][1][:50], f"files with a strengthened induction: {fixed}/{len(code)}", "" if keys[n - 1] in proved else "NEVER-PROVED")
