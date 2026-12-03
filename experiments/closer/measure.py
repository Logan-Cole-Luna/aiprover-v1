"""See "Residual Closer Plan.md".

    PYTHONPATH=experiments/obstruction:. aiprover/nix/tools/bin/python3 -m experiments.closer.measure [controls]
"""

import collections
import glob
import json
import random
import re
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from aiprover_orchestration.lean.checker import STANDARD_AXIOMS, LeanChecker, forbidden_problems
from aiprover_orchestration.paths import WORKSPACE
from experiments.countermodel import pipeline
from experiments.countermodel.provenance_strict import body, norm
from experiments.obstruction import mine

OUT = Path("experiments/closer/work")
CLOSER = ("(first | rfl | assumption | trivial | exact? | decide | omega | (simp_all; done) | (norm_num; done)"
          " | linarith | (push_cast; ring_nf; done) | aesop)")
ALL = f"all_goals {CLOSER}"
checker = LeanChecker(WORKSPACE, 4, 300)
HEARTBEATS = 0  # the sensitivity arm sets this for the target declaration only


def header(name):
    return rf"(?ms)^(?:private )?(?:theorem|lemma)\s+{re.escape(name)}(?![\w'.]).*?(?=:=\s*by\b)"


def parse_prompt(prompt):
    fixed = prompt.find("Lean 4 statement of this theorem is FIXED")
    setting = re.search(r"```lean\n(.*?)```", prompt, re.S)
    target = re.search(r"```lean\n(.*?)```", prompt[fixed:], re.S) if fixed >= 0 else None
    if not (setting and target and ":= by" in target[1]):
        return None
    head = "" if setting[1].startswith("import") else "import Mathlib\nset_option autoImplicit false\n\n"
    return head + setting[1], target[1].split(":= by")[0].strip()


def tail_of(text):
    opened = re.findall(r"(?m)^(?:namespace|section)\b[ \t]*(\S*)", text)
    return "".join(f"\nend {n}" for n in reversed(opened[len(re.findall(r"(?m)^end\b", text)):]))


def assemble(setting, source):
    """The setting verbatim, then the declarations of the file that the setting does not hold
    (helpers and target), then the closing of the setting's namespaces."""
    names = set(re.findall(r"(?m)^(?:private |protected |noncomputable )*(?:theorem|lemma|def|abbrev|instance|inductive|structure)\s+([^\s({\[:]+)", setting))
    mine_ = []
    for part in pipeline.DECL.split(source)[1:]:
        declared = re.match(r"(?:private |protected |noncomputable )*(?:theorem|lemma|def|abbrev|instance)\s+([^\s({\[:]+)", part)
        if declared and declared[1] in names:
            continue
        mine_.append(re.sub(r"(?m)^(?:end|namespace|section)\b.*$\n?", "", part))
    return f"{setting.rstrip()}\n\n{''.join(mine_).rstrip()}\n{tail_of(setting)}\n"


def check(source, name, stubs, path):
    """(accepted, result)"""
    r = checker.check_text(f"{source.rstrip()}\n", path)
    if not r.ok:
        return False, r
    # `#print axioms` goes right after the target, inside its namespace.
    at = re.search(header(name), source)
    nxt = at and re.search(r"(?m)^(?:theorem|lemma|def|end|namespace)\b", source[at.end():])
    cut = at.end() + nxt.start() if nxt else len(source)
    r = checker.check_text(f"{source[:cut].rstrip()}\n#print axioms {name}\n{source[cut:]}", path)
    axioms = set().union(*r.axioms.values()) if r.axioms else None
    allowed = STANDARD_AXIOMS | ({"sorryAx"} if stubs else set())
    return r.ok and axioms is not None and not axioms - allowed and len(r.sorry_warnings) <= stubs, r


def fill(source, name, setting):
    given = set(re.findall(r"(?m)^(?:theorem|lemma|def)\s+([^\s({\[:]+)", setting)) - {name}
    parts, count = pipeline.DECL.split(source), 0
    for i, part in enumerate(parts):
        declared = re.match(r"[\w ]*?(?:theorem|lemma|def|abbrev|instance)\s+([^\s({\[:]+)", part)
        if declared and declared[1] not in given:
            part, a = pipeline.HOLE.subn(lambda m: m[1] + CLOSER, part)
            part, b = re.subn(r":=\s*sorry\b", lambda m: f":= by {CLOSER}", part)
            parts[i], count = part, count + a + b
    return "".join(parts), count


STARTS = re.compile(r"^\s*(?:(?:private |protected )?(?:have|let|suffices|show|obtain|theorem|lemma|example|calc|refine|exact|apply|case)\b|·|\||_ )")


def append(source, errors):
    """The closer where a block reports unsolved goals. An inline `by tac` gets `; all_goals ...`
    on its own line; a block that ends its line gets a line at its own indentation. Spots that
    cannot be edited safely (closing brackets after the block, a calc or where in the way) are
    skipped, and the same line is never edited twice."""
    lines, edits = source.split("\n"), {}
    for e in errors:
        m = re.search(r"\.lean:(\d+):(\d+):\s*error[^\n]*?unsolved goals", e)
        if not m or int(m[1]) > len(lines):
            continue
        row, col = int(m[1]) - 1, int(m[2])
        line = lines[row]
        code = re.sub(r"\s+--.*$", "", line)
        if line[col:col + 2] == "by" and code[col + 2:].strip():
            if code.rstrip()[-1] in ")]⟩}" or code.count("(") != code.count(")") or code.count("⟨") != code.count("⟩"):
                continue
            edits[row] = ("inline", code.rstrip() + f"; {ALL}")
            continue
        base = col if line[col:col + 1] == "·" else None
        if base is None:
            start = row
            while start and not STARTS.match(lines[start]):
                start -= 1
            base = len(lines[start]) - len(lines[start].lstrip())
        end, inner = row, None
        for j in range(row + 1, len(lines)):
            if not lines[j].strip():
                continue
            i = len(lines[j]) - len(lines[j].lstrip())
            if i <= base:
                break
            end, inner = j, i if inner is None else min(inner, i)
        if lines[end].strip() == ALL or re.match(r"\s*(?:_\s*[=≤<≥>]|where\b|\|)", lines[min(end + 1, len(lines) - 1)]):
            continue
        edits.setdefault(end, ("after", " " * (inner if inner is not None else base + 2) + ALL))
    for row in sorted(edits, reverse=True):
        kind, text = edits[row]
        if kind == "inline":
            lines[row] = text
        else:
            lines.insert(row + 1, text)
    return "\n".join(lines), len(edits)


def repair(source, name, setting, stubs, stem):
    ok, r = check(source, name, stubs, OUT / f"{stem}_orig.lean")
    if ok:
        return "already complete"
    if r.timed_out:
        return "timeout"
    text, holes = fill(source, name, setting)
    if HEARTBEATS:
        text = re.sub(header(name), lambda m: f"set_option maxHeartbeats {HEARTBEATS} in\n{m[0]}", text, count=1)
    goals = any("unsolved goals" in e for e in r.errors)
    if not holes and not goals:
        return "nothing to act on"
    for turn in range(3):
        ok, r = check(text, name, stubs, OUT / f"{stem}_r{turn}.lean")
        if ok:
            return "recovered"
        if r.timed_out:
            return "timeout"
        text, added = append(text, r.errors)
        if not added or turn == 2:
            return "not closed"


ORDER = ["already complete", "recovered", "not closed", "timeout", "nothing to act on", "setting altered", "no usable file"]


def one(job):
    n, key, samples = job
    name = key[1]
    record = {"n": n, "problem": key[0], "lemma": name, "files": [], "b0": None, "refuted_helpers": []}
    usable = [x for x in samples if x.get("lean") and "4.23" in x["toolchain"] and parse_prompt(x["prompt"])
              and re.search(header(name), x["lean"])]
    usable.sort(key=lambda x: (x["status"] == "sorry", "unsolved goals" in str(x.get("check"))), reverse=True)
    if not usable:
        record["outcome"] = "no usable file"
        return record
    setting, statement = parse_prompt(usable[0]["prompt"])
    base = checker.check_text(f"{setting}\n{statement} := by sorry\n{tail_of(setting)}\n", OUT / f"L{n}_base.lean")
    if base.ok:
        stubs = len(base.sorry_warnings) - 1
        record["b0"] = check(f"{setting}\n{statement} := by\n  intros\n  {ALL}\n{tail_of(setting)}\n", name, stubs, OUT / f"L{n}_b0.lean")[0]
    seen = set()
    for k, x in enumerate(usable):
        if len(record["files"]) == 3:
            break
        if x["lean"] in seen:
            continue
        seen.add(x["lean"])
        setting, statement = parse_prompt(x["prompt"])
        source = assemble(setting, re.sub(header(name), lambda _: statement + " ", x["lean"], count=1))
        own_stubs = checker.check_text(f"{setting}\n{tail_of(setting)}\n", OUT / f"L{n}_{k}_setting.lean")
        if not own_stubs.ok or forbidden_problems(source.replace("sorry", "skip")):
            record["files"].append("setting altered")
            continue
        record["files"].append(repair(source, name, setting, len(own_stubs.sorry_warnings), f"L{n}_{k}"))
        record["refuted_helpers"] += refute(source, name, setting, f"L{n}_{k}")
        if record["files"][-1] in ("recovered", "already complete"):
            break
    record["outcome"] = min(record["files"], key=ORDER.index)
    return record


def refute(source, name, setting, stem):
    given = set(re.findall(r"(?m)^(?:theorem|lemma|def)\s+([^\s({\[:]+)", setting)) | {name}
    parts, spans = pipeline.DECL.split(source), []
    for i, part in enumerate(parts):
        declared = re.match(r"(?:private |protected )?(?:theorem|lemma)\s+([^\s({\[:]+)", part)
        if declared and declared[1] not in given and ":= by" in part:
            end = re.search(r"(?m)^(?:end|namespace|section|open|set_option|/-)", part)
            rest = part[end.start():] if end else ""
            parts[i] = part[:part.index(":= by")] + ":= by\n  plausible\n\n" + rest
            spans.append((i, declared[1]))
    if not spans:
        return []
    r = checker.check_text("".join(parts), OUT / f"{stem}_helpers.lean")
    out = []
    for i, helper in spans:
        first = "".join(parts[:i]).count("\n") + 1
        last = first + parts[i].count("\n")
        for e in r.errors:
            m = re.search(r"\.lean:(\d+):", e)
            if m and first <= int(m[1]) <= last and "Found a counter-example" in e:
                out.append((helper, f"{stem}_helpers", e.split("error", 1)[-1][:400]))
    return out


def short_flags(F):
    strict = {tuple(k) for k in json.load(open("experiments/countermodel/own_strict.json"))}
    flagged = set()
    for f in sorted(glob.glob("aiprover-results/results/*/trace.json")):
        d = json.load(open(f))
        for s in d["steps"]:
            key = (d.get("problem") or {}).get("uuid"), s.get("lemma")
            if s.get("event") in ("lemma_proved", "lemma_reused") and key in F and key not in strict:
                proof = norm(s.get("proof")).removeprefix("by")
                if 0 < len(proof) < 40 and any(proof in norm(body(x.get("lean") or "", key[1])).partition(":=")[2] for x in F[key]["samples"]):
                    flagged.add(key)
    return strict, flagged


def controls():
    pool = []
    for f in sorted(glob.glob("aiprover-results/results/*/trace.json")):
        d = json.load(open(f))
        if "4.23" not in (d.get("lean_environment") or {}).get("toolchain", ""):
            continue
        for s in d["steps"]:
            if s.get("backend") == "aiprover" and isinstance(s.get("samples"), list):
                pool += [(s["lemma"], x["lean"], s["prompt"]) for x in s["samples"] if x.get("status") == "verified" and x.get("lean")]
    random.Random(20261202).shuffle(pool)
    done, used = [], set()
    for name, lean, prompt in pool:
        if len(done) == 10:
            break
        parsed = parse_prompt(prompt)
        if name in used or not parsed or not re.search(header(name), lean):
            continue
        setting, statement = parsed
        source = assemble(setting, re.sub(header(name), lambda _: statement + " ", lean, count=1))
        s = checker.check_text(f"{setting}\n{tail_of(setting)}\n", OUT / "ctl_setting.lean")
        stubs = len(s.sorry_warnings)
        if not s.ok or not check(source, name, stubs, OUT / f"ctl_{len(done)}_full.lean")[0]:
            continue
        proof = body(source, name).rstrip()
        cut, _, last = proof.rpartition("\n")
        # The last line must be a whole tactic of a longer proof.
        if cut.count("\n") < 3 or last.strip().startswith(("--", ")", "]", "⟩")) or cut.rstrip().endswith((":= by", ",", "[")):
            continue
        used.add(name)
        broken = source.replace(proof, cut + "\n", 1)
        if cut.rstrip().endswith(("by", "=>")):
            broken = source.replace(proof, cut + " sorry\n", 1)
        done.append((name, last.strip()[:60], repair(broken, name, setting, stubs, f"ctl_{len(done)}")))
        print("control", done[-1], flush=True)
    print("controls", collections.Counter(d[2] for d in done))


def rerun(src="records.json", dst="records_v2.json"):
    """Redo only the lemmas of an earlier run that ended 'not closed'."""
    old = json.load(open(OUT / src))
    F = mine.failures()
    strict, flagged = short_flags(F)
    redo = [r for r in old if r["outcome"] == "not closed"]
    print(f"redoing {len(redo)} of {len(old)}", flush=True)
    new = {}
    with ThreadPoolExecutor(4) as pool:
        for r in pool.map(one, [(r["n"], (r["problem"], r["lemma"]), F[r["problem"], r["lemma"]]["samples"]) for r in redo]):
            r["short_flag"] = (r["problem"], r["lemma"]) in flagged
            new[r["n"]] = r
            print(r["n"], r["lemma"][:40], r["outcome"], flush=True)
    records = [new.get(r["n"], r) for r in old]
    json.dump(records, open(OUT / dst, "w"), indent=1, ensure_ascii=False)
    usable = [r for r in records if r["outcome"] != "no usable file"]
    gain = [r for r in usable if r["outcome"] == "recovered" and not r["b0"]]
    print(collections.Counter(r["outcome"] for r in records), f"gain {len(gain)} of {len(usable)} ({len(gain) / len(usable):.1%})")
    print("DONE")


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    if sys.argv[1:] == ["rerun"]:
        return rerun()
    if sys.argv[1:] == ["rerun_hb"]:
        global HEARTBEATS
        HEARTBEATS = 800000
        return rerun("records_v2.json", "records_v3.json")
    if sys.argv[1:] == ["controls"]:
        return controls()
    F = mine.failures()
    strict, flagged = short_flags(F)
    keys = sorted((k for k in F if k not in strict), key=str)
    print(f"population {len(keys)}; flagged short {len(flagged)}", flush=True)
    jobs = [(n, k, F[k]["samples"]) for n, k in enumerate(keys, 1)]
    records = []
    with ThreadPoolExecutor(4) as pool:
        for r in pool.map(one, jobs):
            r["short_flag"] = (r["problem"], r["lemma"]) in flagged
            records.append(r)
            print(r["n"], r["lemma"][:40], r["outcome"], "b0" if r["b0"] else "", len(r["refuted_helpers"]), flush=True)
            json.dump(records, open(OUT / "records.json", "w"), indent=1, ensure_ascii=False)
    for label, rows in (("all", records), ("without flagged", [r for r in records if not r["short_flag"]])):
        usable = [r for r in rows if r["outcome"] != "no usable file"]
        gain = [r for r in usable if r["outcome"] == "recovered" and not r["b0"]]
        print(f"{label}: {len(rows)} lemmas, usable {len(usable)}; {collections.Counter(r['outcome'] for r in rows)}; "
              f"B0 {sum(bool(r['b0']) for r in usable)}; gain {len(gain)} ({len(gain) / len(usable):.1%}); "
              f"refuted helper {sum(bool(r['refuted_helpers']) for r in usable)}")
    print("DONE")


if __name__ == "__main__":
    main()
