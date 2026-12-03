"""Do the Mathlib names in learned clauses resolve in the pinned Mathlib (4.23)? Absence claims are tested separately."""
import glob, json, re, collections
from pathlib import Path
from aiprover_orchestration.lean.checker import LeanChecker
from aiprover_orchestration.paths import WORKSPACE

rows = json.load(open("experiments/clauses.json"))
own = set()
for f in glob.glob("aiprover-results/results/srv_2026101*_OpenAIMath_004*/trace.json") + glob.glob("aiprover-results/results/srv_202610[12]*_GSimple*/trace.json") + glob.glob("aiprover-results/results/srv_20261021_203715_Monster*/trace.json"):
    for s in json.load(open(f))["steps"]:
        for t in (s.get("prompt"), s.get("lean"), s.get("source")):
            if isinstance(t, str):
                own |= set(re.findall(r"(?m)^\s*(?:theorem|lemma|def|abbrev|structure|inductive)\s+([^\s({\[:]+)", t))
own_short = {n.split(".")[-1] for n in own}
SKIP = {"rfl", "exact", "simp", "omega", "decide", "linarith", "nlinarith", "aesop", "by", "fun", "sorry", "Nat", "Int"}
def names(text):
    return [n for n in re.findall(r"`([A-Za-z_][\w.'₂₀-₉]*)`", text) if n not in SKIP and n not in own and n.split(".")[-1] not in own_short and not n.startswith("h10q") and len(n) > 2]
ABS = re.compile(r"(?:\bno\b|\bnot\b|\bnone\b|lacks?|absent|missing|does not exist|has no|without)", re.I)
todo = sorted({n for r in rows for n in names(r["fact"])})
text = "import Mathlib\nopen Nat Finset\n" + "".join(f"#check @{n}\n" for n in todo)
Path("experiments/clause_names.lean").write_text(text)
res = LeanChecker(WORKSPACE, 1, 900).check_file(Path("experiments/clause_names.lean"))
bad = set()
for e in res.errors:
    m = re.search(r"clause_names\.lean:(\d+):", e)
    if m: bad.add(todo[int(m[1]) - 3])
print(len(todo), "names;", len(bad), "unresolved;", "timed out" if res.timed_out else "")
claims = collections.Counter(); flagged = []
for i, r in enumerate(rows):
    for sent in re.split(r"(?<=[.;])\s+", r["fact"]):
        ns = names(sent)
        if not ns: continue
        absent = bool(re.search(r"\b(?:no|has no|have no|lacks?|absent|missing|does not exist|doesn't exist|none exists)\b[^.]{0,60}`", sent, re.I) or re.search(r"`[^`]+`[^.]{0,40}(?:does not exist|is absent|is missing|does not hold|is not in Mathlib)", sent, re.I))
        for n in ns:
            if absent and n in bad: claims["absence claim, name does not resolve (consistent)"] += 1
            elif absent and n not in bad: claims["absence claim, but the name resolves (check)"] += 1; flagged.append((i, "ABSENCE-BUT-EXISTS", n, sent[:200]))
            elif n in bad: claims["name used as existing but does not resolve (check)"] += 1; flagged.append((i, "UNRESOLVED", n, sent[:200]))
            else: claims["name used, resolves"] += 1
print(dict(claims))
json.dump(flagged, open("experiments/clause_flags.json", "w"), indent=1, ensure_ascii=False)
for f in flagged[:60]: print(f)
