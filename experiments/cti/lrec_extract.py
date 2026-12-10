import glob, json, re
for f in sorted(glob.glob("aiprover-results/results/*/trace.json")):
    d = json.load(open(f))
    S = [s for s in d["steps"] if s.get("lemma") == "lrecF'_len_bound"]
    calls = [s for s in S if s.get("backend") == "aiprover" and s.get("prompt")]
    if not calls:
        continue
    p = calls[0]["prompt"]
    code = re.search(r"```lean\n(.*?)```", p, re.S).group(1)
    open("experiments/cti/lrec_context.lean", "w").write(code)
    at = p.find("Lean 4 statement of this theorem is FIXED")
    print(f, "\n", p[at:at + 2500])
    for k in ("def lrecF'", "def Str", "abbrev Str", "inductive CobhamClass", "inductive CobF", "def smash", "def concat", "namespace"):
        for m in re.finditer(re.escape(k), code):
            print("-----", m.start(), code[m.start():m.start() + 500])
            break
    print("EVENTS", [(s.get("event"), s.get("action"), str(s.get("diagnosis") or s.get("reason") or "")[:700]) for s in S if s["kind"] == "decision"])
    break
