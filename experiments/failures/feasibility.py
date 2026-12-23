"""Prediction of the cost of a computational proof from small slices.

    python -m experiments.failures.feasibility FILE.lean --full K:CASES \
        --slice K:CASES --slice K:CASES [--slice K:CASES]

FILE holds a complete Lean file in which `{k}` stands for the size of the
slice, such as `∀ n : Fin 28, n.val < {k} → ...`. The author of the proof
supplies the slices and their numbers of cases, since neither follows reliably
from the text: equal numbers of cases differ in cost with the encoding.

Cost is the processor time and the peak memory of the Lean process, so that
the wait for a Lean slot and the load of the machine are not counted.
"""

import argparse
import resource
import tempfile
from dataclasses import asdict, dataclass
from pathlib import Path

from aiprover_orchestration.lean.checker import LeanChecker
from aiprover_orchestration.limits import lean_address_megabytes
from aiprover_orchestration.orchestrator.failures import Failure
from aiprover_orchestration.paths import TEMP_DIR, WORKSPACE

SLICE_SECONDS = 30  # limit of one slice
FULL_SECONDS = 300  # limit of the full check
# A prediction must exceed the limit by this factor to exclude the proof.
MARGIN = 2.0
# Cost beyond the smallest slice: below the first a slope is mostly noise, and
# from the second on no larger slice is measured.
MIN_SECONDS = 0.5
ENOUGH_SECONDS = 5

# Output of a process that ran out of memory or was killed for its memory.
EXHAUSTED = ("bad_alloc", "out of memory", "with code 137", "with code 143")


@dataclass
class Sample:
    cases: int
    seconds: float
    megabytes: float
    # "ok", "time", "memory", or the error for which no cost is known.
    outcome: str


def measure(checker: LeanChecker, text: str, cases: int, limit: int) -> Sample:
    """Elaborate `text` and measure its process, which must be the only child
    of this one. The peak is the largest of all children so far, so slices
    are measured in increasing order."""
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    with tempfile.TemporaryDirectory(dir=TEMP_DIR) as directory:
        result = checker.check_text(text, Path(directory) / "Slice.lean", limit)
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    seconds = after.ru_utime + after.ru_stime - before.ru_utime - before.ru_stime
    if result.ok:
        outcome = "ok"
    elif result.timed_out:
        # A killed process is not accounted for; it used at most the limit.
        outcome, seconds = "time", limit
    elif any(sign in result.output for sign in EXHAUSTED):
        outcome = "memory"
    else:
        outcome = result.error_report(300)
    return Sample(cases, seconds, after.ru_maxrss / 1024, outcome)


def extrapolate(first: float, last: float, small: int, large: int, full: int):
    """The line through two measurements, at `full` cases."""
    slope = max(0.0, last - first) / (large - small)
    return last + slope * (full - large)


def probe(
    checker: LeanChecker,
    lemma: str,
    template: str,
    slices: list[tuple[int, int]],
    full: tuple[int, int],
    limit: int = FULL_SECONDS,
) -> tuple[dict, Failure | None]:
    """Measure the (k, cases) `slices` of `template` in increasing order and
    predict the cost of `full`. Returns the witness, and a failure if the
    prediction exceeds the limits of time or memory by MARGIN."""
    samples = []
    for k, cases in sorted(slices, key=lambda item: item[1]):
        text = template.replace("{k}", str(k))
        samples.append(measure(checker, text, cases, SLICE_SECONDS))
        spent = samples[-1].seconds - samples[0].seconds
        if samples[-1].outcome != "ok" or spent > ENOUGH_SECONDS:
            break
    memory = lean_address_megabytes()
    first, last = samples[0], samples[-1]
    if len(samples) == 1 and last.outcome in ("time", "memory"):
        first = Sample(0, 0.0, 0.0, "ok")  # no smaller slice to compare with
    witness = {
        "samples": [asdict(sample) for sample in samples],
        "cases": full[1],
        "limit_seconds": limit,
        "limit_megabytes": memory,
        "verdict": "unknown",
    }
    if last.outcome not in ("ok", "time", "memory") or first is last:
        return witness, None
    seconds, megabytes = (
        extrapolate(
            getattr(first, cost), getattr(last, cost),
            first.cases, last.cases, full[1],
        )
        for cost in ("seconds", "megabytes")
    )
    witness |= {"seconds": round(seconds, 1), "megabytes": round(megabytes)}
    if last.seconds - first.seconds < MIN_SECONDS:
        return witness, None
    exceeded = seconds > MARGIN * limit or megabytes > MARGIN * memory
    witness["verdict"] = "infeasible" if exceeded else "feasible"
    if not exceeded:
        return witness, None
    reason = (
        f"{last.cases} of {full[1]} cases took {last.seconds:.0f} s and "
        f"{last.megabytes:.0f} MB; all cases would take about {seconds:.0f} s "
        f"and {megabytes:.0f} MB, beyond {limit} s or {memory} MB"
    )
    statement = template.replace("{k}", str(full[0]))
    return witness, Failure(
        "infeasible_computation", lemma, statement, "measured", reason, witness
    )


def pair(text: str) -> tuple[int, int]:
    k, cases = text.split(":")
    return int(k), int(cases)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("file", type=Path)
    parser.add_argument("--slice", type=pair, action="append", required=True)
    parser.add_argument("--full", type=pair, required=True)
    parser.add_argument("--limit", type=int, default=FULL_SECONDS)
    parser.add_argument("--workspace", type=Path, default=WORKSPACE)
    arguments = parser.parse_args()
    witness, failure = probe(
        LeanChecker(arguments.workspace),
        arguments.file.stem,
        arguments.file.read_text(),
        arguments.slice,
        arguments.full,
        arguments.limit,
    )
    print(failure.reason if failure else f"not excluded: {witness}")


if __name__ == "__main__":
    main()
