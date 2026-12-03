"""Does assemble() keep verified files verified? Files not used as controls."""
import glob, json, random, re, collections
from pathlib import Path
from aiprover_orchestration.lean.checker import LeanChecker
from aiprover_orchestration.paths import WORKSPACE
from experiments.closer import measure as m

pool = []
for f in sorted(glob.glob("aiprover-results/results/*/trace.json")):
    d = json.load(open(f))
    if "4.23" not in (d.get("lean_environment") or {}).get("toolchain", ""):
        continue
    for s in d["steps"]:
        if s.get("backend") == "aiprover" and isinstance(s.get("samples"), list):
            pool += [(s["lemma"], x["lean"], s["prompt"]) for x in s["samples"] if x.get("status") == "verified" and x.get("lean")]
random.Random(77).shuffle(pool)
out, seen, ck = collections.Counter(), set(), LeanChecker(WORKSPACE, 4, 300)
bad = []
for name, lean, prompt in pool:
    if sum(out.values()) == 30: break
    parsed = m.parse_prompt(prompt)
    if name in seen or not parsed or not re.search(m.header(name), lean): continue
    seen.add(name); setting, st = parsed
    n = sum(out.values())
    base = ck.check_text(f"{setting}\n{m.tail_of(setting)}\n", m.OUT / f"a_{n}_set.lean")
    raw = re.sub(m.header(name), lambda _: st + " ", lean, count=1)
    # the file as the prover wrote it must itself pass, else the sample is not a valid test
    if not base.ok or not m.check(raw, name, len(base.sorry_warnings), m.OUT / f"a_{n}_raw.lean")[0]:
        out["raw fails (excluded)"] += 0; continue
    ok, r = m.check(m.assemble(setting, raw), name, len(base.sorry_warnings), m.OUT / f"a_{n}_asm.lean")
    out["assembled passes" if ok else "assembled FAILS"] += 1
    if not ok: bad.append((name, (r.errors or [""])[0][:200].replace("\n", " ")))
print(dict(out)); [print(b) for b in bad]
