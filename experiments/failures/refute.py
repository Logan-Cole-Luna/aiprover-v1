"""Refutation of lemma statements before a sketch is accepted, without a model.

Three searches run in order: the small elements of each type (`box`),
Plausible's random testing (`plausible`), and a local search that increases the
violation of the conclusion (`climb`). The searches evaluate compiled code
(search.lean) and prove nothing. Each point that they return is substituted
into the statement, whose negation Lean then checks by `decide`; a refutation
counts only if that check rests on the standard axioms.

Statements that share their definitions are tested in one Lean file per step.
A file that exceeds its time is split into files of one statement.
"""

import itertools
import re
import time
from dataclasses import dataclass, field
from pathlib import Path

from aiprover_orchestration.lean.checker import LeanChecker
from aiprover_orchestration.orchestrator.failures import Failure

from reuse import (
    HEADER,
    Binder,
    bound_of,
    certified,
    elaborated,
    family_text,
    sections,
    telescope,
)

SEARCH = Path(__file__).with_name("search.lean").read_text()
STEPS = ("box", "plausible", "climb")
STEP_SECONDS = 15  # for one statement; four steps and the check fit in 60
BOX_POINTS = 5000  # of all variables together
CLIMB_MOVES, CLIMB_RESTARTS = 400, 25
# Values of variables on which the type of another variable depends.
PARAMETERS = {"Nat": ("3", "8", "1", "0")}
TYPE_VALUE = "(Fin 3)"
DATA = r"(Nat|Int|Bool|List|Array|Finset|BitVec|Fin|Prod)\b"
PROPOSITION = r"@(LT\.lt|LE\.le|Eq|Ne|Membership\.mem|Dvd\.dvd|Exists)\b|(And|Or|Not|Iff)\b|∀"
CHECK = "by first | decide +kernel | (simp [{point}]; done) | (norm_num [{point}]; done)"


@dataclass
class Outcome:
    failure: Failure | None = None
    step: str = ""  # the search that found the counterexample
    untested: dict[str, str] = field(default_factory=dict)  # reason by step
    rejected: str = ""  # a counterexample that Lean did not confirm
    seconds: float = 0.0  # share of the time of the files
    value: int | None = None  # of a refuted bound, proved for its family


@dataclass(frozen=True)
class Instance:
    """A statement with its parameters fixed, as a predicate of one point."""

    point_type: str
    pattern: str
    body: str
    arguments: tuple[str, ...]  # of the statement; `{point}` is the point

    def search(self, name: str, step: str, largest: bool) -> str:
        """The test of one step; `largest` seeks the largest violation, so
        that the value found refutes as many bounds as possible."""
        variables = max(1, sum("{point}" in text for text in self.arguments))
        call = (
            f"Refute.{'best' if largest else 'scan'} {name}_score {round(BOX_POINTS ** (1 / variables))}"
            if step == "box"
            else f"Refute.climb {name}_score {CLIMB_MOVES} {10**9 if largest else 0}"
        )
        tries = 1 if step == "box" else CLIMB_RESTARTS
        return (
            f"def {name}_score : {self.point_type} → ℕ × ℤ :=\n"
            f"  fun {self.pattern} => Refute.Score.score ({self.body})\n"
            f"example : ∀ point : Refute.Found ({call}), "
            f"({name}_score point.point).2 ≤ 0 := by\n"
            f"  plausible (config := {{ numInst := {tries} }})"
        )

    def derivation(self, point: str) -> str:
        """A proof of `False` from the statement `h` at `point`."""
        check = CHECK.format(point=point)
        arguments = " ".join(self.arguments).format(point=point, check=f"({check})")
        return f"exact absurd (@h {arguments}) ({check})"


def instances(printed: str) -> list[Instance]:
    """The instances of a canonical statement that the searches test."""
    binders, conclusion = telescope(printed)
    kinds = [kind_of(binder, binders[index + 1 :]) for index, binder in enumerate(binders)]
    choices = [
        (TYPE_VALUE,) if kind == "type" else PARAMETERS.get(binder.type, ())
        for binder, kind in zip(binders, kinds)
        if kind in ("type", "parameter")
    ]
    found = []
    for values in itertools.islice(itertools.product(*choices), 4):
        remaining, replaced = iter(values), {}
        data, hypotheses, arguments = [], [], []
        size = kinds.count("data")
        for binder, kind in zip(binders, kinds):
            type = substitute(binder.type, replaced)
            if kind in ("type", "parameter"):
                replaced[binder.name] = next(remaining)
                arguments.append(replaced[binder.name])
            elif kind == "instance":
                replaced[binder.name or "_"] = f"(inferInstance : {type})"
                arguments.append("inferInstance")
            elif kind == "data":
                position = len(data)
                path = ".2" * position + (".1" if position < size - 1 else "")
                arguments.append(f"{{point}}{path}")
                data.append((binder.name or "_", type))
            else:
                hypotheses.append(str(Binder(binder.name, type)))
                arguments.append("{check}")
        pattern = "⟨" + ", ".join(name for name, _ in data) + "⟩"
        found.append(
            Instance(
                " × ".join(f"({type})" for _, type in data) or "Unit",
                pattern if size > 1 else data[0][0] if data else "_",
                "".join(hypotheses) + substitute(conclusion, replaced),
                tuple(arguments),
            )
        )
    return found


def kind_of(binder: Binder, later: list[Binder]) -> str:
    if binder.instance:
        return "instance"
    if re.match(r"(Type|Sort)\b", binder.type):
        return "type"
    if re.match(PROPOSITION, binder.type):
        return "hypothesis"
    if not binder.name:
        return "data" if re.match(DATA, binder.type) else "hypothesis"
    dependent = any(
        re.search(rf"\b{binder.name}\b", other.type)
        for other in later
        if other.name and not re.match(PROPOSITION, other.type) and not other.instance
    )
    return "parameter" if dependent else "data"


def substitute(text: str, values: dict[str, str]) -> str:
    return re.sub(r"\bv\d+\b", lambda match: values.get(match[0], match[0]), text)


class Refuter:
    def __init__(self, checker: LeanChecker, scratch: Path, clock=time.monotonic,
                 steps: tuple[str, ...] = STEPS, plausible: str = "plausible"):
        """`clock` measures the time of the steps, and `plausible` is the
        tactic with its configuration."""
        self.checker, self.scratch, self.clock = checker, Path(scratch), clock
        self.steps, self.plausible = steps, plausible

    def refute(self, definitions: str, statements: dict[str, str]) -> dict[str, Outcome]:
        """The outcome for each statement (`theorem <name> ...`) by name."""
        self.definitions, self.statements = definitions, statements
        self.outcomes = {name: Outcome() for name in statements}
        started = self.clock()
        self.types, errors = elaborated(
            self.checker, definitions, statements, self.scratch / "types.lean"
        )
        self._share(started, statements)
        for name, error in errors.items():
            self.outcomes[name].untested["elaboration"] = error[:500]
        open_names = list(self.types)
        for step in self.steps:
            self._run(step, open_names)
            open_names = [name for name in open_names if not self.outcomes[name].failure]
        return self.outcomes

    def _share(self, started: float, names) -> None:
        seconds = (self.clock() - started) / max(1, len(names))
        for name in names:
            self.outcomes[name].seconds += seconds

    def _check(self, label: str, parts: dict[str, str], seconds: int, prelude=""):
        """The messages of each part of a file, and whether it timed out."""
        text = "\n\n".join(
            [HEADER, prelude, self.definitions]
            + [f"-- {name}\n{part}" for name, part in parts.items()]
        )
        path = self.scratch / f"{label}.lean"
        result = self.checker.check_text(text, path, timeout=seconds)
        outputs = sections(result.output, text, list(parts))
        # Plausible prints the end of a test without a position, in order.
        ends = re.findall(r"^(?:Unable to find|Gave up).*", result.output, re.M)
        silent = [name for name, output in outputs.items() if ": error" not in output]
        if len(ends) == len(silent):
            for name, end in zip(silent, ends):
                outputs[name] += end
        return result, outputs

    def _run(self, step: str, names: list[str]) -> None:
        parts, instance_of = {}, {}
        for name in names:
            statement = f"{self.statements[name]} := by sorry\n"
            if step == "plausible":
                parts[name] = f"{statement}example : type_of% @{name} := by {self.plausible}"
                continue
            for number, instance in enumerate(instances(self.types[name])):
                part = f"{name}_i{number}"
                instance_of[part] = name, instance
                parts[part] = instance.search(part, step, bool(bound_of(self.types[name])))
        if not parts:
            return
        started = self.clock()
        prelude = "" if step == "plausible" else SEARCH
        result, outputs = self._check(step, parts, STEP_SECONDS * len(names), prelude)
        self._share(started, names)
        if result.timed_out or crashed(result):
            if len(names) > 1:
                for name in names:
                    self._run(step, [name])
            else:
                self.outcomes[names[0]].untested[step] = (
                    "time" if result.timed_out else f"crash: {result.output[:200]}"
                )
            return
        for part, output in outputs.items():
            name, instance = instance_of.get(part, (part, None))
            outcome = self.outcomes[name]
            if outcome.failure:
                continue
            if "Found a counter-example" not in output:
                if ": error" in output or "Gave up" in output:
                    outcome.untested.setdefault(step, reason(output))
                continue
            outcome.untested.pop(step, None)
            if step == "plausible":
                found = plausible_point(output, self.types[name])
                if not found:
                    outcome.rejected = output[:500]
                    continue
                instance, point = found
                violation = None
            else:
                point = re.search(r"^point := (.*?)\nissue:", output, re.S | re.M)[1]
                violation = int(re.search(r"^issue: (-?\d+) ≤ 0", output, re.M)[1])
            self._confirm(name, step, instance, point, violation)

    def _confirm(self, name, step, instance, point, violation) -> None:
        """Have Lean check the negation, and the family of a refuted bound."""
        outcome = self.outcomes[name]
        witness = f"{name}_point"
        # A statement about types of every universe fails if it fails in `Type`.
        universes = set(re.findall(r"\b(?:Type|Sort) \(?(?:max )?(\w+)", self.types[name]))
        levels = f".{{{', '.join('0' for _ in universes)}}}" if universes else ""
        refutation = (
            f"def {witness} : {instance.point_type} := {point}\n\n"
            f"theorem {name}_refuted : ¬ (type_of% @{name}{levels}) := by\n  intro h\n  "
            f"{instance.derivation(witness)}\n#print axioms {name}_refuted"
        )
        parts = {name: f"{self.statements[name]} := by sorry\n{refutation}"}
        bound, value = bound_of(self.types[name]), None
        if bound and violation is not None:
            value = bound.value(violation)
            parts["family"] = family_text(
                f"{name}_family", bound, value, family_proof(instance, witness, bound, value)
            )
        started = self.clock()
        result, outputs = self._check(f"{name}_refuted", parts, STEP_SECONDS)
        self._share(started, [name])
        if not certified(result, f"{name}_refuted"):
            outcome.rejected = f"{step}: {point}: {outputs[name] or result.output}"[:800]
            return
        if certified(result, f"{name}_family"):
            outcome.value = value
        outcome.step = step
        outcome.failure = Failure(
            kind="false_statement",
            lemma=name,
            statement=self.statements[name],
            evidence="lean",
            reason=f"Lean checked the negation at a point found by {step}",
            witness={"point": point, "refutation": refutation},
        )


def family_proof(instance: Instance, witness: str, bound, value: int) -> str:
    """`False` from the bound at the witness, whose value Lean computes."""
    check = CHECK.format(point=witness)
    arguments = " ".join(instance.arguments).format(point=witness, check=f"({check})")
    sides = f"¬ value {'<' if bound.strict else '≤'} bound"
    if not bound.upper:
        sides = f"¬ bound {'<' if bound.strict else '≤'} value"
    return (
        f"have contradiction : ∀ value : ℕ, value = {value} → {sides} := by omega\n"
        f"  exact contradiction _ ({check}) (@h {arguments})"
    )


def plausible_point(output: str, printed: str) -> tuple[Instance, str] | None:
    """The values that Plausible printed, in the order of the variables."""
    values = [
        value for name, value in re.findall(r"^([^\s:]+) := (.*)$", output, re.M)
    ]
    binders, _ = telescope(printed)
    kinds = [kind_of(binder, binders[index + 1 :]) for index, binder in enumerate(binders)]
    if set(kinds) - {"data", "hypothesis"} or kinds.count("data") != len(values):
        return None
    point = f"({', '.join(values)})" if values else "()"
    return instances(printed)[0], point


def crashed(result) -> bool:
    """Whether Lean ended without reporting an error of the file."""
    return not result.ok and ": error" not in result.output


def reason(output: str) -> str:
    """A short class for an error that prevented a test."""
    for pattern, label in (
        (r"noncomputable|failed to compile|cannot evaluate|does not have executable", "not computable"),
        (r"Space|SampleableExt", "no enumeration of a type"),
        (r"Score|Decidable|[Tt]estable", "undecidable proposition"),
        (r"Gave up", "no point satisfies the hypotheses"),
        (r"failed to synthesize|inferInstance", "missing instance"),
    ):
        if re.search(pattern, output):
            return label
    return "other: " + " ".join(output.split())[:300]
