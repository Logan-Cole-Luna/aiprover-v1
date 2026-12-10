import glob, json, re
rows = json.load(open("experiments/cti/premise_out/rows.json"))
def part(i, a, b=None):
    t = open(glob.glob(f"experiments/cti/premise_out/{i:03d}_*.txt")[0]).read().split(a)[1]
    return t.split(b)[0] if b else t
for i in (23, 24, 27):
    print(f"=== #{i} statements"); print(part(i, "## statements\n", "\n\n## timeline")[:1500])
for i in (17, 24, 38, 40, 48, 49, 81):
    x = rows[i - 1]
    d = json.load(open(f"aiprover-results/results/{x['run']}/trace.json"))["steps"]
    at = next(j for j, s in enumerate(d) if s.get("event") == "lemma_handback" and s.get("lemma") == x["name"] and s.get("action") == "split")
    h = d[at]
    print(f"=== #{i} {x['name']} split:", {k: str(v)[:900] for k, v in h.items() if k not in ("index", "kind", "stage", "elapsed_seconds", "event", "lemma", "worker", "round")})
    print("  WIN:", part(i, "## winning proof\n", "\n\n## helpers")[:500])
for i, n in ((80, 1500), (40, 1800)):
    print(f"=== #{i} helpers/win"); print(part(i, "## winning proof\n", "## last failed attempt")[:n]); print("--- failed"); print(part(i, "## last failed attempt\n")[:900])
