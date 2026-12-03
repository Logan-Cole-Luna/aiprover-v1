"""Do standard tactics or exact? close the clustered goals? Up to 2 instances per cluster."""

import collections
import json
import re
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from aiprover_orchestration.lean.checker import LeanChecker
from aiprover_orchestration.paths import WORKSPACE
from experiments.obstruction import mine

OUT = Path("experiments/obstruction/probes")
SUITES = {
    "tactics": "first\n    | omega\n    | (simp; done)\n    | (norm_num; done)\n    | (push_cast; ring_nf; done)\n    | (ring_nf; done)\n    | aesop (config := { warnOnNonterminal := false })",
    "exact?": "exact?",
}


def full_goals():
    """(lemma, target) -> (context lines, target, setting)"""
    out = {}
    for key, r in mine.failures().items():
        for x in r["samples"]:
            text = (x.get("check") or {}).get("diagnostics") or ""
            setting = re.search(r"```lean\n(.*?)```", x["prompt"], re.S)
            for chunk in mine.DIAG.split(text):
                if not chunk.lstrip().startswith("unsolved goals") or not setting or "4.23" not in x["toolchain"]:
                    continue
                for block in re.split(r"\n\s*\n", chunk.lstrip()[len("unsolved goals"):]):
                    if "⊢" in block:
                        context, target = block.split("⊢", 1)
                        out.setdefault((key[1], " ".join(target.split())), (context, target.split("Try this")[0].rstrip(), setting[1]))
    return out


def quantify(context):
    """The printed context as quantifiers and lets, in its original order."""
    entries = []
    for line in context.strip("\n").split("\n"):
        if line.startswith("case ") or not line.strip():
            continue
        if line.startswith(" ") and entries:
            entries[-1] += "\n" + line
        else:
            entries.append(line)
    out = []
    for e in entries:
        names, _, rest = e.partition(" :")
        names = names.replace("✝", "_d")
        typ, let, value = rest.partition(" :=")
        if let:
            out.append(f"let {names} : {typ.strip()} :=\n      {value.strip()}\n   ")
        elif names.startswith("inst"):
            out.append(f"∀ [{typ.strip()}],")
        else:
            out.append(f"∀ ({names} : {typ.strip()}),")
    return "\n    ".join(out)


def source(context, target, setting, tactic):
    head = "" if setting.startswith("import") else "import Mathlib\nset_option autoImplicit false\n\n"
    opened = re.findall(r"(?m)^(?:namespace|section)\b[ \t]*(\S*)", setting)
    tail = "".join(f"\nend {n}" for n in reversed(opened[len(re.findall(r"(?m)^end\b", setting)):]))
    levels = sorted(set(re.findall(r"\bu_\d+\b", context + target)))
    levels = f"universe {' '.join(levels)}\n" if levels else ""
    return (f"{head}{setting}\n{levels}open Classical in\nexample :\n    {quantify(context)}\n    ({target}) := by\n"
            f"  intros\n  {tactic}\n{tail}\n")


def main():
    OUT.mkdir(exist_ok=True)
    clusters = json.load(open("experiments/obstruction/clusters_85.json"))
    goals = full_goals()
    checker = LeanChecker(WORKSPACE, 3, 240)

    def probe(job):
        n, j, (context, target, setting) = job
        base = checker.check_text(source(context, target, setting, "sorry"), OUT / f"C{n}_{j}_base.lean")
        if not base.ok:
            return n, j, "not rebuildable: " + (base.errors[0].split("error", 1)[-1][:160] if base.errors else "?")
        # Errors of the setting would have shown in the base check; any error now is the tactic's.
        for label, tactic in SUITES.items():
            r = checker.check_text(source(context, target, setting, tactic), OUT / f"C{n}_{j}_{label[0]}.lean")
            if r.ok:
                return n, j, f"closed by {label}"
        return n, j, "open"

    jobs = []
    for n, c in enumerate(clusters, 1):
        picked = [goals[g["lemma"], g["target"]] for g in c["goals"] if (g["lemma"], g["target"]) in goals][:2]
        jobs += [(n, j, p) for j, p in enumerate(picked)]
    with ThreadPoolExecutor(3) as pool:
        results = list(pool.map(probe, jobs))
    by = collections.defaultdict(list)
    for n, _, verdict in results:
        by[n].append(verdict)
    order = ["closed by tactics", "closed by exact?", "open", "not rebuildable"]
    summary = {n: min((x.split(":")[0] for x in v), key=order.index) for n, v in by.items()}
    json.dump({"instances": results, "clusters": summary}, open("experiments/obstruction/triage.json", "w"), indent=1)
    print("clusters", len(clusters), collections.Counter(summary.values()))
    for n, v in summary.items():
        print(f"C{n} {v} :: {clusters[n-1]['goals'][0]['target'][:90]}")


if __name__ == "__main__":
    main()
