"""Whether linear premises over natural numbers imply a linear goal.

    python3 -m experiments.failures.premises OMEGA_OUTPUT [LEMMA]

`decide` returns values that satisfy every premise and violate the goal, or a
Farkas certificate: nonnegative multipliers whose combination of the premises
and the negated goal is contradictory. A point shows that arithmetic from the
premises cannot prove the goal; it does not show that the goal is false. Both
answers are checked in exact arithmetic, since the solver (HiGHS, through
scipy) works in floating point.

The premises are stated by the caller. `from_omega` reads them from the
message of a failed `omega` call, so that Lean translates the hypotheses, but
the instances of the lemmas must already be in the context of that call.
"""

import itertools
import re
import sys
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp

from aiprover_orchestration.orchestrator.failures import Failure

# Bound of the search, as integer points of unbounded regions may be large.
LARGEST_VALUE = 10**4


@dataclass(frozen=True)
class Linear:
    """The constraint `sum of coefficient * variable <= bound`."""

    name: str
    coefficients: dict[str, int]
    bound: int

    def holds(self, point: dict[str, int]) -> bool:
        value = sum(c * point[v] for v, c in self.coefficients.items())
        return value <= self.bound

    def negated(self) -> "Linear":
        opposite = {v: -c for v, c in self.coefficients.items()}
        return Linear(f"not {self.name}", opposite, -self.bound - 1)


# A premise holds if one of its alternatives does: an implication `P -> Q`
# between constraints is `[P.negated(), Q]`.
Premise = Linear | list[Linear]


@dataclass(frozen=True)
class Answer:
    point: dict[str, int] | None = None
    # One certificate, multipliers by name, for each choice of alternatives.
    certificates: tuple[dict[str, Fraction], ...] = ()
    # False if the solver found neither a point nor a certificate.
    decided: bool = True


def decide(
    premises: list[Premise], goal: Linear, objective: dict[str, int] | None = None
) -> Answer:
    """`objective` is minimized over the violating points."""
    certificates = []
    alternatives = [p if isinstance(p, list) else [p] for p in premises]
    best = None
    for choice in itertools.product(*alternatives):
        system = [*choice, goal.negated()]
        point = integer_point(system, objective or {})
        if point is None:
            certificates.append(farkas(system))
        elif best is None or value(objective, point) < value(objective, best):
            best = point
            if not objective:
                break
    if best is not None:
        return Answer(point=best)
    return Answer(None, tuple(c for c in certificates if c), all(certificates))


def value(objective: dict[str, int] | None, point: dict[str, int]) -> int:
    return sum(c * point[v] for v, c in (objective or {}).items())


def matrix(system: list[Linear]) -> tuple[list[str], np.ndarray, np.ndarray]:
    variables = sorted({v for c in system for v in c.coefficients})
    rows = [[c.coefficients.get(v, 0) for v in variables] for c in system]
    return variables, np.array(rows, float), np.array([c.bound for c in system], float)


def integer_point(
    system: list[Linear], objective: dict[str, int]
) -> dict[str, int] | None:
    variables, rows, bounds = matrix(system)
    result = milp(
        [objective.get(v, 0) for v in variables],
        constraints=LinearConstraint(rows, ub=bounds),
        integrality=np.ones(len(variables)),
        bounds=Bounds(0, LARGEST_VALUE),
    )
    if result.x is None:
        return None
    point = {v: round(x) for v, x in zip(variables, result.x)}
    if min(point.values()) < 0 or not all(c.holds(point) for c in system):
        raise ArithmeticError(f"inexact solver answer: {point}")
    return point


def farkas(system: list[Linear]) -> dict[str, Fraction] | None:
    """Multipliers under which the constraints add up to `0 <= -1`, up to
    nonnegative multiples of the variables; None if only integrality makes
    `system` infeasible."""
    variables, rows, bounds = matrix(system)
    result = linprog(
        np.ones(len(system)), A_ub=-rows.T, b_ub=np.zeros(len(variables)),
        A_eq=[bounds], b_eq=[-1],
    )  # fmt: skip
    if result.x is None:
        return None
    multipliers = [Fraction(x).limit_denominator(10**6) for x in result.x]
    sums = [
        sum(m * c.coefficients.get(v, 0) for m, c in zip(multipliers, system))
        for v in variables
    ]
    total = sum(m * c.bound for m, c in zip(multipliers, system))
    if min(multipliers) < 0 or min(sums, default=0) < 0 or total >= 0:
        return None
    return {c.name: m for m, c in zip(multipliers, system) if m}


def failure(lemma: str, statement: str, names: list[str], answer: Answer) -> Failure:
    """The failure recorded for a violating point. The evidence is computed,
    as the translation of the premises is not checked by Lean."""
    return Failure(
        kind="insufficient_premises",
        lemma=lemma,
        statement=statement,
        evidence="computed",
        reason="Values satisfy the premises and violate the goal: " + ", ".join(names),
        witness=answer.point,
    )


_TERM = re.compile(r"([+-]?)\s*(?:(\d+)\*)?([a-z]\w*)")


def from_omega(output: str) -> tuple[list[Linear], dict[str, str]]:
    """The constraints that a failed `omega` reports, which include the negated
    goal, and the Lean term of each variable. `omega` reports one case of a
    disjunction, so a point of its constraints violates the goal, whereas
    their inconsistency would prove nothing about the other cases."""
    body, _, where = output.partition("\nwhere\n")
    terms = dict(re.findall(r"^ (\w+) := (.+)$", where, re.M))
    system = []
    for line in body.partition("satisfy the constraints\n")[2].splitlines():
        match = re.fullmatch(
            r"\s*(?:(-?\d+) ≤ )?([^≤≥=]+?)(?: (≤|≥|=) (-?\d+))?", line
        )
        left = [(s, int(n or 1), v) for s, n, v in _TERM.findall(match[2])] if match else []
        if not left or (match[1] is None and match[3] is None):
            raise ValueError(f"unknown constraint: {line}")
        up = {v: -n if s == "-" else n for s, n, v in left}
        down = {v: -n for v, n in up.items()}
        if match[1] is not None:
            system.append(Linear(line.strip(), down, -int(match[1])))
        if match[3] in ("≤", "="):
            system.append(Linear(line.strip(), up, int(match[4])))
        if match[3] in ("≥", "="):
            system.append(Linear(line.strip(), down, -int(match[4])))
    return system, terms


if __name__ == "__main__":
    constraints, meaning = from_omega(Path(sys.argv[1]).read_text())
    witness = integer_point(constraints, {})
    print({meaning.get(v, v): n for v, n in witness.items()} if witness else None)
