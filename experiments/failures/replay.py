"""Failures recorded in the traces, labeled by kind, and the measurements of
Phase 0 of docs/failure_guided_plan.md. No model is called, and no trace is
changed.

    aiprover/nix/tools/bin/python3 -m experiments.failures.replay [--sample N --seed S]

Writes temp/failure_guided/{failures.jsonl,pool.json,summary.json}. With
--sample, prints that many labels with their texts, stratified by kind.
"""

import argparse
import collections
import json
import random
import re
from dataclasses import asdict
from pathlib import Path

from aiprover_orchestration.lean.text import normalize
from aiprover_orchestration.orchestrator.failures import (
    KINDS,
    Failure,
    answered,
    false_lemmas,
    kinds_in,
    renamed_key,
)
from aiprover_orchestration.orchestrator.structures import (
    declared_names,
    extract_block,
    parse_lemmas,
    recorded_lemmas,
    statement_key,
)
from aiprover_orchestration.utils.vocabulary import modernize

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "temp" / "failure_guided"
COPY = "imported_"
REVIEWED = "a reviewer rejected its decomposition"
# A Mathlib-style name that did not resolve; local variables are not dotted.
UNRESOLVED = re.compile(
    r"[Uu]nknown (?:identifier|constant) [`'‘]([A-Z][\w']*\.[\w.']+)"
)


def load_runs():
    """(name, trace) of every distinct run, with current names."""
    for path in sorted((ROOT / "results").glob("*/trace.json")):
        name = path.parent.name
        original = path.parent.parent / name.removeprefix(COPY) / "trace.json"
        if name.startswith(COPY) and original.exists():
            continue
        trace = json.loads(path.read_text())
        trace["steps"] = modernize(trace["steps"])
        yield name, trace


def current_from(steps):
    """Index from which a run used the present proving phase: the resumption
    before the first handback that names no worker chain."""
    start = None
    for step in steps:
        if step.get("event") == "resumed":
            start = step["index"]
        if step.get("event") == "prover_handback" and "worker" not in step:
            return start or 0
    return float("inf")


def cause(text):
    """Why a failure of kind `other` ended, as far as the record shows."""
    if "object file" in text or "environment failure" in text:
        return "environment"
    if re.search(r"timed out|timeout|ran out of time", text):
        return "timeout"
    if "no proof of" in text or "forbidden construct" in text:
        return "no complete proof"
    return "Lean errors" if "error:" in text else "unstated"


class Run:
    """The failures, proposals, and refutations of one trace."""

    def __init__(self, name, trace, seen):
        self.name, self.steps = name, trace["steps"]
        self.theorem = trace.get("theorem_name") or "solution"
        self.current = current_from(self.steps)
        self.failures, self.proposals = [], []
        self.refuted = {}  # lemma name to index of its compiled refutation
        self.known, self.sketch = {}, {}
        self.parts = {}  # lemma to the lemmas it was last split into
        self.own = set()  # names that the formalization declares
        self.proved = {
            step["lemma"]: step["index"]
            for step in self.steps
            if step.get("event") == "lemma_proved"
        }
        for step in self.steps:
            self.read(step, seen)
        self.pair_responses()

    def missing(self, text):
        """The unresolved Mathlib names in Lean errors; a name under a
        declaration of the problem itself is none."""
        return sorted({name for name in UNRESOLVED.findall(text)
                       if name.split(".")[0] not in self.own})

    def add(self, step, kind, lemma, evidence, reason, **witness):
        self.failures.append(Failure(
            kind, lemma, self.known.get(lemma, ""), evidence, reason[:4000],
            {"run": self.name, "index": step["index"],
             "period": "current" if step["index"] >= self.current
             else "before" if self.current < float("inf") else "earlier",
             **witness},
        ))

    def propose(self, step, lemmas):
        for lemma in lemmas:
            self.known[lemma.name] = lemma.statement
            self.proposals.append(
                (self.name, step["index"], lemma.name, lemma.statement))

    def read(self, step, seen):
        event, label = step.get("event"), step.get("label") or ""
        if step["kind"] == "model_call" and label.startswith("sketch"):
            response = step["response"] or ""
            lemmas = parse_lemmas(extract_block(response, "lemmas"))
            self.sketch = {lemma.name for lemma in lemmas}
            if response not in seen:  # A forked run repeats its parent.
                self.propose(step, lemmas)
            else:
                self.known |= {x.name: x.statement for x in lemmas}
            seen.add(response)
        elif step["kind"] == "lean_check" and step["ok"]:
            match = re.search(r"theorem (\S+)_refuted : ¬", step["source"])
            if match:
                self.refuted.setdefault(match.group(1), step["index"])
        elif event == "formalization_compiled":
            self.own |= declared_names(step["definitions"])
            self.own |= set(re.findall(r"(?m)^namespace (\w+)",
                                       step["definitions"]))
            self.own |= {name.split(".")[0] for name in self.own}
        elif event == "sketch_accepted":
            self.known |= {
                x.name: x.statement for x in recorded_lemmas(step["lemmas"])}
        elif event == "lemma_reinstated":
            self.propose(step, recorded_lemmas([step["statement"]]))
        elif event == "prover_handback":
            self.describe(step, step["reason"], "handback")
        elif event == "lemma_escalation":
            # A handback is the account of the same failure by the prover.
            if not any(f.witness["stage"] == "handback" for f in self.failures):
                if step["diagnosis"]:
                    self.describe(step, step["diagnosis"], "escalation",
                                  action=step["action"])
            elif step["action"] == "refute":
                self.add(step, "false_statement", step["lemma"], "lean",
                         step["diagnosis"], stage="escalation",
                         action="refute")
            new = recorded_lemmas(step.get("new_lemmas") or [])
            self.propose(step, new)
            if step["action"] == "split":
                self.parts[step["lemma"]] = [lemma.name for lemma in new]
            if step["action"] == "restate" and step.get("statement"):
                self.propose(step, recorded_lemmas([step["statement"]]))
        elif event == "prover_budget_exhausted" and step.get("errors"):
            missing = self.missing(step["errors"])
            self.add(step, "missing_declaration" if missing else "other",
                     step["lemma"], "lean", step["errors"], stage="attempt",
                     **({"names": missing} if missing
                        else {"cause": cause(step["errors"])}))
        elif event == "sketch_judged" and step["verdict"] == "REVISE":
            false = false_lemmas(step["issues"], "", self.sketch)
            for lemma, hedge in false.items():
                self.add(step, "false_statement", lemma, "argued",
                         step["issues"], stage="verdict", hedged=hedge)
            if not false:
                self.add(step, "other", "", "argued", step["issues"],
                         stage="verdict", cause="weak decomposition")
        elif event in ("sketch_rejected", "theorem_refuted"):
            text = step.get("refutation") or "\n".join(step["problems"])
            if event == "theorem_refuted" or "solution is false" in text:
                self.add(step, "false_statement", self.theorem,
                         "lean" if event == "theorem_refuted" else "argued",
                         text, stage="theorem")
            elif REVIEWED not in text:
                missing = self.missing(text)
                self.add(step, "missing_declaration" if missing else "other",
                         "", "lean", text, stage="compile",
                         **({"names": missing} if missing
                            else {"cause": "sketch does not compile"}))

    def describe(self, step, text, stage, **witness):
        """Label a handback or diagnosis of `step["lemma"]`; a claim about
        another lemma is a failure of that lemma."""
        own = step["lemma"]
        false = false_lemmas(text, own, self.known)
        for lemma, hedge in false.items():
            self.add(step, "false_statement", lemma, "lean" if
                     witness.get("action") == "refute" else "argued", text,
                     stage=stage, hedged=hedge,
                     **(witness if lemma == own else {"reported_on": own}))
        if own not in false:
            kind, *also = kinds_in(text)
            more = {"cause": cause(text)} if kind == "other" else {}
            self.add(step, kind, own, "argued", text, stage=stage, also=also,
                     **witness, **more)

    def outcome(self, lemma):
        """`closed`, `reduced` to lemmas of a split of which some are open,
        or `open`."""
        if lemma not in self.proved:
            return "open"
        parts = self.parts.get(lemma, [])
        return "closed" if all(
            self.outcome(part) == "closed" for part in parts) else "reduced"

    def pair_responses(self):
        """Give each handback what followed it on its lemma: the action of
        an escalation, `attempt` if the lemma was handed back again first,
        or nothing if the record ends before either."""
        for failure in self.failures:
            if failure.witness["stage"] != "handback":
                continue
            failure.witness["action"] = next(
                (step.get("action", "attempt") for step in self.steps
                 if step["index"] > failure.witness["index"]
                 and step.get("event") in ("lemma_escalation",
                                           "prover_handback")
                 and step["lemma"] == failure.lemma), "")


# ── Measurements ──────────────────────────────────────────────────────────


def response_gate(failures, rng):
    """Per period, the share of answered failures whose action is not a
    response to their kind, with an interval that resamples runs."""
    table = {}
    for period in ("current", "before", "earlier"):
        rows = [f for f in failures if f.witness["period"] == period
                and f.witness["stage"] in ("handback", "escalation")
                and "reported_on" not in f.witness]
        done = [f for f in rows if f.witness.get("action")
                and f.witness["action"] != "rejected"]
        wrong = collections.Counter(f.witness["run"] for f in done if not
                                    answered(f.kind, f.witness["action"]))
        size = collections.Counter(f.witness["run"] for f in done)
        shares = []
        for _ in range(4000 * (len(size) > 1)):
            pick = rng.choices(list(size), k=len(size))
            shares.append(sum(wrong[r] for r in pick)
                          / sum(size[r] for r in pick))
        shares.sort()
        table[period] = {
            "failures": len(rows), "lemmas": len({f.lemma for f in rows}),
            "kinds": collections.Counter(f.kind for f in rows),
            "answered": len(done), "mismatched": sum(wrong.values()),
            "unanswered": len(rows) - len(done),
            "pairs": collections.Counter(
                f"{f.kind}/{f.witness['action']}" for f in done),
            "interval": [shares[100], shares[-100]] if shares else None,
        }
    return table


def false_gate(runs):
    """Distinct proposed statements, those reported false, and those of
    them that were proposed again. A proved member of the family of a false
    statement is no recurrence."""
    proposals = [p for run in runs for p in run.proposals]
    distinct = {(run, statement_key(text)) for run, _, _, text in proposals}
    proved = {
        (run.name, statement_key(run.known.get(step["lemma"], "")))
        for run in runs for step in run.steps
        if step.get("event") == "lemma_proved"}
    false = {}
    for run in runs:
        for f in run.failures:
            if f.kind != "false_statement" or not f.statement \
                    or f.witness["stage"] == "theorem":
                continue
            key = (run.name, statement_key(f.statement))
            entry = false.setdefault(key, {
                "run": run.name, "lemma": f.lemma, "statement": f.statement,
                "tier": "hedged", "found": f.witness["index"]})
            if f.lemma in run.refuted:
                entry["tier"] = "lean"
            elif not f.witness.get("hedged") and entry["tier"] == "hedged":
                entry["tier"] = "argued"
    for entry in false.values():
        for name, key in (
            ("exact", statement_key), ("renamed", renamed_key),
            ("family", lambda text: renamed_key(text, numerals=False)),
        ):
            own = key(entry["statement"])
            entry[name] = sorted({
                (run, lemma, index) for run, index, lemma, text in proposals
                if key(text) == own and (
                    run != entry["run"] or lemma != entry["lemma"]
                    or index > entry["found"]
                    or name == "family" and statement_key(text)
                    != statement_key(entry["statement"]))
                and (run, statement_key(text)) not in proved})
    accepted = {
        (run.name, statement_key(text)) for run in runs for step in run.steps
        if step.get("event") in ("sketch_accepted", "lemma_escalation")
        for text in step.get("lemmas") or step.get("new_lemmas") or []}
    return {"proposed": len(distinct),
            "only_rejected": len(distinct - accepted),
            "false_only_rejected": len(set(false) - accepted),
            "proved": len(distinct & proved),
            "proposed_across_runs": len({key for _, key in distinct}),
            "false": list(false.values())}


def costs(runs):
    """USD, hours of model calls, and hours of Lean checks by period and by
    the kind of failure of the lemma each was spent on. The recorded time of
    a check includes its wait for a Lean slot, so `lean_busy_hours` counts
    only the part after the preceding check ended."""
    table = collections.defaultdict(lambda: [0, 0.0, 0.0, 0.0, 0.0])
    for run in runs:
        ahead = collections.defaultdict(list)
        for f in run.failures:
            ahead[f.lemma].append((f.witness["index"], f.kind))
        last_end = 0.0
        for step in sorted(run.steps, key=lambda s: s["elapsed_seconds"]):
            if step["kind"] == "decision":
                continue
            label = step.get("label") or ""
            lemma = step.get("lemma") or next(
                (part for part in label.split("/") if part in run.known), "")
            later = [kind for index, kind in ahead[lemma]
                     if index >= step["index"]]
            earlier = [kind for index, kind in ahead[lemma]
                       if index < step["index"]]
            # An escalation answers the failure before it; any other work
            # leads to the next failure, or follows the last one.
            if label.startswith("escalation"):
                later = []
            kind = (later[:1] or earlier[-1:] or ["no failure"])[0] \
                if lemma else "not of a lemma"
            period = ("current" if step["index"] >= run.current else "before"
                      if run.current < float("inf") else "earlier")
            row = table[f"{period} | {kind}"]
            hours = step["seconds"] / 3600
            if step["kind"] == "model_call":
                row[0] += 1
                row[1] += step["cost_usd"] or 0
                row[2] += hours
            else:
                end = step["elapsed_seconds"] / 3600
                row[3] += hours
                row[4] += min(hours, max(0.0, end - last_end))
                last_end = end
    return {key: dict(zip((
        "calls", "usd", "model_hours", "lean_hours", "lean_busy_hours"), row))
            for key, row in sorted(table.items())}


def delays(runs):
    """Hours by period and kind from the start of work on a lemma, or its
    preceding failure, to each failure, summed over lemmas that may have run
    at the same time."""
    table = collections.defaultdict(lambda: [0, 0.0])
    for run in runs:
        at = {step["index"]: step["elapsed_seconds"] for step in run.steps}
        since = {}
        for step in run.steps:
            lemma = step.get("lemma") or (step.get("label") or "").split("/")[0]
            begun = step["elapsed_seconds"] - step.get("seconds", 0)
            since[lemma] = min(since.get(lemma, begun), begun)
        for f in run.failures:
            if f.witness["stage"] not in ("handback", "attempt") \
                    or "reported_on" in f.witness:
                continue
            end = at[f.witness["index"]]
            row = table[f"{f.witness['period']} | {f.kind}"]
            row[0] += 1
            row[1] += max(0.0, end - since.get(f.lemma, end)) / 3600
            since[f.lemma] = end
    return {key: dict(zip(("failures", "wall_hours"), row))
            for key, row in sorted(table.items())}


def ledger_counts():
    """Distinct entries of the project ledgers by project, kind, and status;
    the ledger of a task repeats entries of its project."""
    entries = {}
    for path in sorted((ROOT / "data" / "projects").rglob("ledger.jsonl")):
        project = path.relative_to(ROOT / "data" / "projects").parts[0]
        for line in filter(str.strip, path.read_text().splitlines()):
            entry = json.loads(line)
            key = project, entry.get("title"), entry.get("body")
            entries.setdefault(key, f"{entry['kind']}/{entry.get('status')}")
    return collections.Counter(entries.values())


def pilot_pool(runs):
    """Lemmas that were handed back, escalated, or failed an attempt, with
    the outcome of each and whether a library holds the answer."""
    library = collections.defaultdict(list)
    for path in sorted((ROOT / "libraries").rglob("*.lean")):
        if {".lake", "views"} & set(path.parts):
            continue
        text = normalize(path.read_text())
        for match in re.finditer(
            r"\b(?:theorem|lemma) (\S+) "
            r"((?:(?!\b(?:theorem|lemma) ).)*?) :=", text
        ):
            place = f"{path.relative_to(ROOT / 'libraries')}:{match[1]}"
            library[match[2]].append(place)
            library[match[1]].append(place)
    pool = {}
    for run in runs:
        for f in run.failures:
            if not f.statement or f.witness["stage"] not in (
                    "handback", "escalation", "attempt") \
                    or f.witness.get("cause") == "environment":
                continue
            entry = pool.setdefault((run.name, f.lemma), {
                "run": run.name, "lemma": f.lemma, "statement": f.statement,
                "kinds": {}, "attempts": [],
                "outcome": run.outcome(f.lemma),
                "refuted": f.lemma in run.refuted,
                "in_library": library.get(statement_key(f.statement), []),
                # A library may qualify the names in a statement.
                "name_in_library": library.get(f.lemma, [])})
            entry["statement"] = f.statement
            entry["kinds"][f.kind] = entry["kinds"].get(f.kind, 0) + 1
            entry["attempts"].append({
                key: f.witness.get(key)
                for key in ("index", "period", "stage", "action", "cause")
                if f.witness.get(key)} | {"kind": f.kind})
    for entry in pool.values():
        typed = [kind for kind in entry["kinds"] if kind != "other"]
        entry["kind"] = max(typed or entry["kinds"], key=entry["kinds"].get)
        # Failed at least once and later closed: the outcome can vary.
        entry["suited"] = not entry["refuted"] and (
            entry["outcome"] == "closed" or any(
                a["stage"] == "handback" for a in entry["attempts"]))
    return list(pool.values())


def show_sample(failures, size, seed):
    rng = random.Random(seed)
    share = max(1, size // len(KINDS))
    for kind in KINDS:
        rows = [f for f in failures if f.kind == kind]
        for f in rng.sample(rows, min(share, len(rows))):
            print(f"\n## {kind} | {f.witness} | {f.lemma}\n"
                  + " ".join(f.reason.split())[:900])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sample", type=int, default=0)
    parser.add_argument("--seed", type=int, default=0)
    options = parser.parse_args()
    seen: set[str] = set()
    runs = [Run(name, trace, seen) for name, trace in load_runs()]
    failures = [f for run in runs for f in run.failures]
    if options.sample:
        show_sample(failures, options.sample, options.seed)
        return
    OUT.mkdir(parents=True, exist_ok=True)
    with open(OUT / "failures.jsonl", "w") as out:
        for f in failures:
            out.write(json.dumps(asdict(f), ensure_ascii=False) + "\n")
    pool = pilot_pool(runs)
    (OUT / "pool.json").write_text(
        json.dumps(pool, ensure_ascii=False, indent=1))
    summary = {
        "runs": len(runs),
        "labels": collections.Counter(
            f"{f.witness['period']} | {f.witness['stage']} | {f.kind}"
            for f in failures),
        "A": response_gate(failures, random.Random(0)),
        "D": false_gate(runs),
        "costs": costs(runs),
        "delays": delays(runs),
        "ledgers": ledger_counts(),
        "pool": collections.Counter(
            f"{e['kind']} | {e['outcome']} | library="
            f"{bool(e['in_library'] or e['name_in_library'])}" for e in pool if e["suited"]),
    }
    text = json.dumps(summary, ensure_ascii=False, indent=1)
    (OUT / "summary.json").write_text(text)
    print(text)


if __name__ == "__main__":
    main()
