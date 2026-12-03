"""Premise test: a dossier per lemma that AIProver failed with induction and was later proved.

    python3 -I experiments/cti/premise.py aiprover-results/results experiments/cti/premise_out
"""

import collections
import glob
import json
import re
import sys
from pathlib import Path

traces, out = sys.argv[1], Path(sys.argv[2])
out.mkdir(parents=True, exist_ok=True)

IND = r"\binduction'?\b|\.rec\b|\.induction|induct"
SIGNALS = {
    "generalizing": r"\bgeneralizing\b",
    "revert": r"\brevert\b",
    "strong/custom": r"strong_induction|strongRec|Nat\.rec|\busing\b|_ind\b|\.induction_on|induction_on",
    "suffices_all": r"(suffices|have)\b[^\n]*∀",
    "mutual": r"\bmutual\b",
    "conj_motive": r"∧[^\n]*:= by[\s\S]{0,200}induction",
}


def body(src, name):
    m = re.search(r"(?m)^(?:theorem|lemma)\s+" + re.escape(name) + r"(?![\w'.])", src)
    if not m:
        return None
    n = re.search(r"(?m)^(?:theorem|lemma|def|end|namespace)\s", src[m.end() :])
    return src[m.start() : m.end() + n.start() if n else len(src)]


def header(text):
    return re.sub(r"\s+", "", re.split(r":=\s*by\b", text)[0]) if text else ""


def fixed(prompt):
    at = prompt.find("Lean 4 statement of this theorem is FIXED")
    found = re.search(r"```lean\n(.*?)```", prompt[at:], re.S) if at >= 0 else None
    return header(found.group(1)) if found else ""


def signals(text):
    return {k for k, p in SIGNALS.items() if re.search(p, text or "")}


lemmas = collections.defaultdict(
    lambda: {"real": 0, "ind": 0, "ok": 0, "runs": collections.defaultdict(list), "sig": set(), "stmts": set(), "failed": []}
)
data = {Path(f).parent.name: json.load(open(f)) for f in sorted(glob.glob(f"{traces}/*/trace.json"))}
for run, d in data.items():
    uuid = (d.get("problem") or {}).get("uuid")
    for s in d["steps"]:
        if s.get("backend") != "aiprover" or not isinstance(s.get("samples"), list):
            continue
        r = lemmas[uuid, s.get("lemma")]
        stmt = fixed(s.get("prompt") or "")
        for x in s["samples"]:
            r["ok"] += x.get("status") == "verified"
            r["real"] += x.get("status") in ("sorry", "error", "empty", "rejected")
            b = body(x.get("lean") or "", s.get("lemma") or "?")
            if b:
                r["ind"] += bool(re.search(IND, b))
                # Signals anywhere in the attempt's own text for this lemma.
                r["sig"] |= signals(b)
                r["failed"].append((run, x.get("status"), b))
        if stmt:
            r["stmts"].add(stmt)
            r["runs"][run].append(stmt)

rows = []
for key, r in lemmas.items():
    if r["ok"] or not r["ind"]:
        continue
    uuid, name = key
    wins = []
    for run, d in data.items():
        if (d.get("problem") or {}).get("uuid") != uuid:
            continue
        steps = d["steps"]
        for i, s in enumerate(steps):
            if s.get("event") not in ("lemma_proved", "lemma_reused") or s.get("lemma") != name:
                continue
            proof = s.get("proof") or ""
            source = None
            for p in reversed(steps[:i]):
                if p.get("kind") != "model_call":
                    continue
                reply = str(p.get("response") or "") + str(p.get("samples") or "")
                if p.get("lemma") == name or re.search(rf"\b{re.escape(name)}\b", str(p.get("response") or "")):
                    source = {k: p.get(k) for k in ("index", "stage", "role", "backend", "model", "label")}
                    break
            wins.append({"run": run, "index": i, "event": s["event"], "same_run": run in r["runs"],
                         "proof": proof, "helpers": s.get("helpers"), "source": source})
    if not wins:
        continue
    win = next((w for w in wins if w["same_run"] and w["event"] == "lemma_proved"), None) or next(
        (w for w in wins if w["same_run"]), wins[0])
    helpers = json.dumps(win["helpers"], ensure_ascii=False) if win["helpers"] else ""
    text = str(win["proof"])
    new = signals(text + "\n" + helpers.replace("\\n", "\n")) - r["sig"]
    # Statements the lemma had in the winning run, over time.
    stated = list(dict.fromkeys(r["runs"].get(win["run"], [])))
    timeline = []
    for i, s in enumerate(data[win["run"]]["steps"]):
        if s.get("lemma") == name:
            what = s.get("event") or f'{s.get("kind")} {s.get("role")}/{s.get("backend")}/{s.get("model")}'
            if isinstance(s.get("samples"), list):
                what += " " + str(collections.Counter(x.get("status") for x in s["samples"]))
            timeline.append(f"{i} {what}")
    row = {"uuid": uuid, "name": name, "primary": r["real"] >= 3, "real": r["real"], "run": win["run"],
           "same_run": win["same_run"], "event": win["event"], "source": win["source"], "new_signals": sorted(new),
           "statements_in_run": len(stated), "proof_chars": len(text), "has_helpers": bool(helpers),
           "proof_has_induction": bool(re.search(IND, text + helpers))}
    rows.append(row)
    n = len(rows)
    last = r["failed"][-1][2]
    (out / f"{n:03d}_{name[:50]}.txt").write_text(
        json.dumps(row, indent=1) + "\n\n## statements\n" + "\n".join(stated) + "\n\n## timeline\n" + "\n".join(timeline[:60])
        + "\n\n## winning proof\n" + text + "\n\n## helpers\n" + helpers.replace("\\n", "\n") + "\n\n## last failed attempt\n" + last
    )
(out / "rows.json").write_text(json.dumps(rows, indent=1, ensure_ascii=False))
c = collections.Counter
print("rows", len(rows), "primary", sum(x["primary"] for x in rows))
print("same_run", c(x["same_run"] for x in rows), "event", c(x["event"] for x in rows))
print("source", c((x["source"] or {}).get("backend", "none") for x in rows), c((x["source"] or {}).get("stage") for x in rows))
print("new signals", c(tuple(x["new_signals"]) for x in rows).most_common())
print("helpers", sum(x["has_helpers"] for x in rows), "no induction", sum(not x["proof_has_induction"] for x in rows), "restated", sum(x["statements_in_run"] > 1 for x in rows))
for i, x in enumerate(rows, 1):
    print(i, "P" if x["primary"] else "-", x["uuid"][:14], x["name"][:42], (x["source"] or {}).get("backend"), "ind" if x["proof_has_induction"] else "noind",
          "H" if x["has_helpers"] else "", "restated" if x["statements_in_run"] > 1 else "", ",".join(x["new_signals"]), x["proof_chars"], "" if x["same_run"] else "OTHER-RUN")
