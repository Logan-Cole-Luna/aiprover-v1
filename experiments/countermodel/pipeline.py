"""Replay failed final files, then test each leftover goal for a counterexample.

    aiprover/nix/tools/bin/python3 -m experiments.countermodel.pipeline
"""

import collections
import glob
import json
import random
import re
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from aiprover_orchestration.lean.checker import LeanChecker
from aiprover_orchestration.paths import WORKSPACE
from experiments.obstruction import mine, triage

OUT = Path("experiments/countermodel/work")
OPTIONS = ("set_option pp.funBinderTypes true\nset_option pp.numericTypes true\n"
           "set_option pp.coercions.types true\nset_option pp.deepTerms true\nset_option pp.proofs true\n")
SEED, SIZE = 20261202, 100


def provenance():
    """Later-proved failed lemmas whose winning proof is AIProver's own text."""
    norm = lambda t: re.sub(r"\s+", "", re.sub(r"--.*|/-[\s\S]*?-/", "", t or ""))
    data = [json.load(open(f)) for f in sorted(glob.glob("aiprover-results/results/*/trace.json"))]
    failed = mine.failures()
    texts = collections.defaultdict(list)
    for d in data:
        uuid = (d.get("problem") or {}).get("uuid")
        for s in d["steps"]:
            if s.get("backend") == "aiprover" and isinstance(s.get("samples"), list):
                texts[uuid, s.get("lemma")] += [norm(x.get("lean")) for x in s["samples"]]
    proved, own = set(), set()
    for d in data:
        uuid = (d.get("problem") or {}).get("uuid")
        steps = d["steps"]
        for i, s in enumerate(steps):
            key = uuid, s.get("lemma")
            if s.get("event") not in ("lemma_proved", "lemma_reused") or key not in failed:
                continue
            proved.add(key)
            proof = norm(s.get("proof")).removeprefix("by")
            if not proof:
                continue
            start = max((j for j, t in enumerate(steps[:i]) if t.get("event") == "aiprover_job_started" and t.get("lemma") == key[1]), default=None)
            checks = [] if start is None else [norm(t.get("source")) for t in steps[start:i] if t.get("kind") == "lean_check"]
            # A hosted model's reply holding the proof wins over a Lean check of it.
            hosted = any(proof in norm(str(t.get("response") or "") + " ".join(str(y.get("lean")) for y in t.get("samples") or [] if isinstance(y, dict)))
                         for t in steps[:i] if t.get("kind") == "model_call" and t.get("backend") != "aiprover")
            if any(proof in t for t in texts[key]) or (not hosted and any(proof in t for t in checks)):
                own.add(key)
    return failed, proved, own


def target_start(source, name):
    m = re.search(rf"(?m)^(?:private )?(?:theorem|lemma)\s+{re.escape(name)}(?![\w'.])", source)
    return m.start() if m else None


DECL = re.compile(r"(?m)^(?=(?:private |noncomputable |protected )?(?:theorem|lemma|def|abbrev|instance|example)\b)")
HOLE = re.compile(r"(?m)(^[ \t]*(?:·[ \t]*)?|\bby[ \t]+|\bby\n[ \t]+|=>[ \t]*|;[ \t]*)sorry(?=[ \t]*(?:--.*)?$)")


def replay_source(source, name, setting):
    """The file with full printing, and the prover's own `sorry` tactics turned into `skip`.
    Declarations named in the setting are left alone: they are stubs of other lemmas."""
    given = set(re.findall(r"(?m)^(?:theorem|lemma|def)\s+([^\s({\[:]+)", setting)) - {name}
    parts = DECL.split(source)
    for i, part in enumerate(parts):
        declared = re.match(r"[\w ]*?(?:theorem|lemma|def|abbrev|instance)\s+([^\s({\[:]+)", part)
        if declared and declared[1] not in given:
            parts[i] = HOLE.sub(r"\1skip", part)
    source = "".join(parts)
    at = target_start(source, name)
    imports = re.findall(r"(?m)^import .*$", source[:at])
    head = re.sub(r"(?m)^import .*\n", "", source[:at])
    return "\n".join(imports) + "\n" + OPTIONS + head + source[at:], "\n".join(imports) + "\n" + head


def leftover(errors):
    out = []
    for e in errors:
        message = e.split("error", 1)[-1]
        if "unsolved goals" not in message:
            continue
        for block in re.split(r"\n\s*\n", message.split("unsolved goals", 1)[1]):
            if "⊢" in block:
                context, target = block.split("⊢", 1)
                out.append((context, target.strip()))
    return list(dict.fromkeys(out))[:8]


def probes(prefix, goals, tactic):
    """One file: the attempt's own preamble, then one probe per goal; its line ranges."""
    opened = re.findall(r"(?m)^(?:namespace|section)\b[ \t]*(\S*)", prefix)
    tail = "".join(f"\nend {n}" for n in reversed(opened[len(re.findall(r"(?m)^end\b", prefix)):]))
    levels = sorted(set(re.findall(r"\bu_\d+\b", str(goals))))
    text = prefix + ("\nuniverse " + " ".join(levels) if levels else "") + "\n"
    ranges = []
    for context, target in goals:
        first = text.count("\n") + 1
        text += f"set_option maxHeartbeats 100000 in\nexample :\n    {triage.quantify(context)}\n    ({target}) := by\n  {tactic}\n\n"
        ranges.append((first, text.count("\n")))
    return text + tail + "\n", ranges


def verdicts(result, ranges):
    found = [[] for _ in ranges]
    for e in result.errors:
        line = re.search(r"\.lean:(\d+):\d+", e)
        for i, (a, b) in enumerate(ranges):
            if line and a <= int(line[1]) <= b:
                found[i].append(e)
    out = []
    for messages in found:
        text = "\n".join(messages)
        if "Found a counter-example" in text:
            out.append(("counterexample", text[:900]))
        elif not messages:
            # plausible's "Unable to find a counter-example" is a warning, not an error.
            out.append(("passed or gave up", ""))
        elif "Gave up" in text:
            out.append(("gave up", ""))
        elif re.search(r"testable|Testable|SampleableExt|Failed to create", text):
            out.append(("type untestable", text[:300]))
        else:
            out.append(("rebuild or tactic error", text[:300]))
    return out


def main():
    failed, proved, own = provenance()
    population = {k: r for k, r in failed.items() if k not in own}
    json.dump({"failed": len(failed), "later_proved": len(proved), "own": sorted(own)}, open(OUT / "provenance.json", "w"), default=str)
    print(f"failed {len(failed)}; later proved {len(proved)}; of those AIProver's own {len(own)}; population {len(population)}", flush=True)
    files = {}
    for key, r in population.items():
        usable = [x for x in r["samples"] if x.get("lean") and "4.23" in x["toolchain"] and target_start(x["lean"], key[1]) is not None]
        # Prefer files that leave goals behind.
        usable.sort(key=lambda x: (x["status"] == "sorry", "unsolved goals" in str(x.get("check"))), reverse=True)
        if usable:
            setting = re.search(r"```lean\n(.*?)```", usable[0]["prompt"], re.S)
            files[key] = usable[0]["lean"], setting[1] if setting else ""
    clusters = json.load(open("experiments/obstruction/clusters_85.json"))
    in_open = {(g["problem"], g["lemma"]) for n in (7, 13, 15, 23, 25, 29) for g in clusters[n - 1]["goals"]}
    sample = random.Random(SEED).sample(sorted(files, key=str), min(SIZE, len(files)))
    chosen = sorted(set(sample) | (in_open & set(files)), key=str)
    print(f"with a usable file {len(files)}; sample {len(sample)}; plus open-cluster lemmas: {len(chosen)} chosen", flush=True)
    checker = LeanChecker(WORKSPACE, 3, 300)

    def one(job):
        n, key = job
        full, prefix = replay_source(files[key][0], key[1], files[key][1])
        replay = checker.check_text(full, OUT / f"L{n}_replay.lean")
        # A printed `sorry` cannot be elaborated back.
        goals = [g for g in leftover(replay.errors) if not re.search(r"\bsorry\b", g[0] + g[1])]
        record = {"problem": key[0], "lemma": key[1], "n": n, "sampled": key in sample, "open_cluster": key in in_open,
                  "later_proved": key in proved, "goals": [], "timed_out": replay.timed_out}
        if goals:
            results = {}
            for label, tactic in (("plausible", "try dsimp only\n  plausible"), ("decide", "try dsimp only\n  decide")):
                text, ranges = probes(prefix, goals, tactic)
                r = checker.check_text(text, OUT / f"L{n}_{label}.lean")
                results[label] = verdicts(r, ranges) if not r.timed_out else [("timeout", "")] * len(goals)
            for (context, target), p, d in zip(goals, results["plausible"], results["decide"]):
                refuted = "proved that the proposition" in d[1] and "is false" in d[1]
                record["goals"].append({"context": context, "target": target, "plausible": p[0], "detail": p[1],
                                        "decide_false": refuted})
        print(n, key[1][:45], len(record["goals"]), collections.Counter(g["plausible"] for g in record["goals"]), flush=True)
        return record

    with ThreadPoolExecutor(3) as pool:
        records = list(pool.map(one, enumerate(chosen, 1)))
    json.dump(records, open(OUT / "records.json", "w"), indent=1, ensure_ascii=False)
    print("DONE", len(records), "with goals", sum(bool(r["goals"]) for r in records))


if __name__ == "__main__":
    main()
