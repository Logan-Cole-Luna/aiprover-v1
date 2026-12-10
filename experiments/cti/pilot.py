"""Pilot, arm A (resampling) with a hosted model. A pipeline check, not evidence.

    aiprover/nix/tools/bin/python3 -m experiments.cti.pilot <traces dir> [--run]

Without --run it only rebuilds each problem from the traces and compiles it.
"""

import glob
import json
import re
import sys
from pathlib import Path

from aiprover_orchestration.agents.claude_cli import invoke_once
from aiprover_orchestration.lean.checker import (
    STANDARD_AXIOMS,
    LeanChecker,
    forbidden_problems,
)
from aiprover_orchestration.paths import WORKSPACE

LEMMAS = ["evalTerm_subst", "evalTerms_vars", "hfs_prod_inj", "hfs_sum_eq_prod"]
MODEL, SAMPLES, ROUNDS, CAP_USD = "sonnet", 2, 3, 1.3  # cap per invocation
OUT = Path(__file__).parent / "pilot_out"
SYSTEM = (
    "You prove Lean 4 (v4.23.0, Mathlib) theorems. Reply with one ```lean block holding "
    "only what replaces `:= by sorry`: first any helper lemmas, then the target theorem "
    "with its statement unchanged and its full proof. No imports, no sorry."
)


def problem(traces: str, name: str) -> tuple[str, str]:
    """(context, statement) from the first stored prover sample that states `name`."""
    declaration = re.compile(rf"(?m)^(?:theorem|lemma)\s+{re.escape(name)}(?![\w'.])")
    for path in sorted(glob.glob(f"{traces}/*/trace.json")):
        for step in json.load(open(path))["steps"]:
            if step.get("lemma") != name or step.get("backend") != "aiprover":
                continue
            samples = step.get("samples")
            for sample in samples if isinstance(samples, list) else []:
                source = sample.get("lean") or ""
                found = declaration.search(source)
                if found and ":= by" in source[found.start() :]:
                    statement = source[found.start() :].split(":= by")[0].rstrip()
                    return source[: found.start()], statement
    raise SystemExit(f"{name}: no stored statement")


def main() -> None:
    traces, run = sys.argv[1], "--run" in sys.argv
    OUT.mkdir(exist_ok=True)
    checker = LeanChecker(WORKSPACE, 1, 600)
    spent, records = 0.0, []
    only = [a for a in sys.argv[2:] if a in LEMMAS]
    for name in only or LEMMAS:
        context, statement = problem(traces, name)
        # Close the namespaces the context leaves open.
        opened = re.findall(r"(?m)^(?:namespace|section)\b[ \t]*(\S*)", context)
        closed = len(re.findall(r"(?m)^end\b", context))
        tail = "".join(f"\nend {n}" for n in reversed(opened[closed:]))
        base = f"{context}{statement} := by sorry\n{tail}\n"
        check = checker.check_text(base, OUT / f"{name}_base.lean")
        print(f"{name}: base compiles={check.ok} sorries={len(check.sorry_warnings)}", flush=True)
        if not run or not check.ok:
            print(check.errors[:2] if not check.ok else "")
            continue
        context_sorries = len(check.sorry_warnings) - 1
        for sample in range(SAMPLES):
            prompt = f"Setting:\n```lean\n{context}```\n\nProve:\n```lean\n{statement} := by sorry\n```"
            record = {"lemma": name, "sample": sample, "solved": False, "rounds": 0, "usd": 0.0}
            for turn in range(ROUNDS):
                if spent >= CAP_USD:
                    record["stopped"] = "spend cap"
                    break
                text, payload, error = invoke_once(
                    prompt, MODEL, SYSTEM, timeout=900, max_budget_usd=CAP_USD - spent
                )
                cost = (payload or {}).get("total_cost_usd") or 0.0
                spent += cost
                record["usd"] += cost
                record["rounds"] = turn + 1
                if error:
                    record["stopped"] = error[:300]
                    break
                block = re.findall(r"```lean\n(.*?)```", text, re.S)
                proof = block[-1] if block else ""
                problems = forbidden_problems(proof) if proof else ["no lean block"]
                # Put the fixed statement in place of the reply's header, so that Lean checks
                # exactly the target however the model wrote it.
                header = rf"(?ms)^theorem\s+{name}(?![\w'.]).*?(?=:=\s*by\b)"
                proof, found = re.subn(header, lambda _: statement + " ", proof, count=1)
                if not found:
                    problems.append("no `theorem` of the target name with a `:= by` proof")
                if not problems:
                    source = f"{context}{proof}\n#print axioms {name}\n{tail}\n"
                    check = checker.check_text(source, OUT / f"{name}_s{sample}_r{turn}.lean")
                    axioms = set().union(*check.axioms.values()) if check.axioms else None
                    allowed = STANDARD_AXIOMS | ({"sorryAx"} if context_sorries else set())
                    if not check.ok:
                        problems = [check.error_report(3000)]
                    elif axioms is None or axioms - allowed or len(check.sorry_warnings) > context_sorries:
                        problems = [f"not accepted: axioms {axioms}"]
                (OUT / f"{name}_s{sample}_r{turn}.reply.md").write_text(f"{text}\n\n---\n{problems}\n")
                if not problems:
                    record["solved"] = True
                    record["context_sorries"] = context_sorries
                    break
                prompt += f"\n\nYour previous attempt:\n{text}\n\nIt failed:\n{problems}\nFix it."
            records.append(record)
            print(record, flush=True)
            (OUT / f"arm_a{'_' + '_'.join(only) if only else ''}.json").write_text(json.dumps(records, indent=1))
    print(f"total spent: ${spent:.2f}")


if __name__ == "__main__":
    main()
