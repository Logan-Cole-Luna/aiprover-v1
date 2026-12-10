"""Sample of 'not closed' files: what is the first error of the last attempt?"""
import json, random, re, collections
from pathlib import Path
from aiprover_orchestration.lean.checker import LeanChecker
from aiprover_orchestration.paths import WORKSPACE
from concurrent.futures import ThreadPoolExecutor
R = [r for r in json.load(open("experiments/closer/work/records.json")) if r["outcome"] == "not closed"]
random.Random(5).shuffle(R)
ck = LeanChecker(WORKSPACE, 4, 300)
def one(r):
    fs = sorted(Path("experiments/closer/work").glob(f"L{r['n']}_*_r*.lean"), key=lambda p: p.stat().st_mtime)
    if not fs: return "no file", ""
    res = ck.check_file(fs[-1])
    if res.timed_out: return "wall timeout", ""
    e = " ".join(res.errors[:1])
    kind = ("heartbeat" if re.search(r"maxHeartbeats|deterministic\) timeout", " ".join(res.errors)) else
            "closer failed (aesop/exact?/linarith)" if re.search(r"aesop|linarith failed|exact\?|failed to synthesize", e) else
            "unsolved goals" if "unsolved goals" in e else "parse/unknown" if re.search(r"expected|unknown (identifier|constant)", e) else "other")
    return kind, e[:140].replace("\n", " ")
with ThreadPoolExecutor(4) as p: out = list(p.map(one, R[:60]))
print(collections.Counter(k for k, _ in out))
for k, e in out:
    if k in ("parse/unknown", "other"): print(k, e)
