"""Compact evidence per primary lemma: escalation events, helpers, induction lines."""

import glob
import json
import re

rows = json.load(open("experiments/cti/premise_out/rows.json"))
P = r"\binduction'?\b|\binduct|generalizing|\brevert\b|\.rec\b|strongRec|termination_by"
for i, x in enumerate(rows, 1):
    if not x["primary"] or x["provenance"] == "aiprover":
        continue
    text = open(glob.glob(f"experiments/cti/premise_out/{i:03d}_*.txt")[0]).read()
    win = text.split("## winning proof\n")[1].split("\n\n## helpers")[0]
    helpers = text.split("## helpers\n")[1].split("\n\n## last failed attempt")[0]
    failed = text.split("## last failed attempt\n")[1]
    d = json.load(open(f"aiprover-results/results/{x['run']}/trace.json"))["steps"]
    events = []
    for s in d:
        if s.get("kind") == "decision" and s.get("lemma") == x["name"] and s.get("event") not in ("lemma_proved", "aiprover_job_started", "aiprover_job_grown"):
            extra = {k: str(v)[:60] for k, v in s.items() if k in ("action", "verdict", "direction", "reason")}
            events.append(s["event"] + (str(extra) if s["event"] != "lemma_direction" and extra else ""))
    ind = lambda t: [line.strip()[:110] for line in t.split("\n") if re.search(P, line)][:5]
    heads = re.findall(r"(?:theorem|lemma|def)\s+[^\s(:{\[]+", helpers)
    print(f"#{i} {x['name'][:55]} [{x['provenance']}] stmts={x['statements_in_run']}")
    print("  events", sorted(set(events)))
    print("  win ind", ind(win), "| helpers", len(heads), [h.split()[1][:35] for h in heads][:5], "helper ind", ind(helpers)[:3])
    print("  failed ind", ind(failed)[:3])
