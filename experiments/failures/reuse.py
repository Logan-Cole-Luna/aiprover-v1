"""Reuse of refutations: a key of elaborated statements, and monotone bounds.

Lean prints the elaborated type with explicit terms, which removes notation,
and `canonical` then numbers the bound variables in the order in which they
are bound. Two statements with one key therefore state the same proposition,
whatever their names, variables, notation, and binder brackets. The key also
covers the definitions that a statement uses, so that it holds across runs.

A refuted bound `E ≤ c` with a witness at which E has the value v refutes
every bound below v. `family_text` proves this once in Lean, after which a new
bound is excluded by a comparison of numbers.
"""

import hashlib
import re
from dataclasses import dataclass
from pathlib import Path

from aiprover_orchestration.lean.checker import LeanChecker, nonstandard_axioms
from aiprover_orchestration.lean.text import normalize, split_declarations
from aiprover_orchestration.orchestrator.structures import refers_to

HEADER = "import Mathlib\nset_option autoImplicit false\nset_option Elab.async false\n"
PRINTED = "".join(
    f"set_option {option} in\n"
    for option in (
        "pp.all true",
        "pp.universes false",
        "pp.safeShadowing false",
        "pp.deepTerms true",
        "pp.maxSteps 1000000",
        "linter.unusedTactic false",
    )
)
TOKEN = re.compile(r"[(){}\[\],⦃⦄]|[^\s(){}\[\],⦃⦄]+")
CLOSING = {"(": ")", "{": "}", "[": "]", "⦃": "⦄"}
NUMERAL = r"\(@OfNat\.ofNat Nat \(nat_lit (\d+)\) \(instOfNatNat \(nat_lit \1\)\)\)"


@dataclass(frozen=True)
class Binder:
    name: str  # empty for a hypothesis or instance that nothing refers to
    type: str
    instance: bool = False

    def __str__(self) -> str:
        if self.instance:
            return f"∀ [{self.name + ' : ' if self.name else ''}{self.type}], "
        if self.name:
            return f"∀ ({self.name} : {self.type}), "
        compound = {"→", "∀", "fun"} & set(outer(TOKEN.findall(self.type)))
        return f"({self.type}) → " if compound else f"{self.type} → "


def outer(tokens: list[str]) -> list[str]:
    """The tokens outside every bracket."""
    found, depth = [], 0
    for token in tokens:
        depth -= token in CLOSING.values()
        if depth == 0 and token not in CLOSING.values():
            found.append(token)
        depth += token in CLOSING
    return found


def closing(tokens: list[str], start: int) -> int:
    """The index of the bracket that closes the one at `start`."""
    depth = 0
    for index in range(start, len(tokens)):
        depth += tokens[index] in CLOSING
        depth -= tokens[index] in CLOSING.values()
        if depth == 0:
            return index
    raise ValueError("unbalanced brackets")


def joined(tokens: list[str]) -> str:
    text = " ".join(tokens)
    return re.sub(r" (?=[)\]},⦄])", "", re.sub(r"(?<=[(\[{⦃]) ", "", text))


class Canonical:
    """Numbers the bound variables of a printed term."""

    def __init__(self):
        self.count = 0

    def rename(self, tokens: list[str], names: dict[str, str]) -> str:
        output, index = [], 0
        while index < len(tokens):
            token = tokens[index]
            if token == "∀":
                binders, rest = self.telescope(tokens[index:], names)
                return joined(output + [f"{''.join(map(str, binders))}{rest}"])
            if token == "fun":
                found, body, names = self.groups(tokens, index + 1, "=>", names)
                binders = " ".join(f"({name} : {type})" for name, type, _ in found)
                return joined(
                    output + ["fun", binders, "=>", self.rename(tokens[body:], names)]
                )
            if token in CLOSING:
                end = closing(tokens, index)
                inside = self.rename(tokens[index + 1 : end], names)
                output.append(f"{token}{inside}{CLOSING[token]}")
                index = end
            else:
                output.append(names.get(token, token))
            index += 1
        return joined(output)

    def groups(self, tokens, index, stop, names):
        """The binder groups from `index` to `stop`, one variable each."""
        found = []
        while tokens[index] != stop:
            end = closing(tokens, index)
            group = tokens[index + 1 : end]
            bound = group[: group.index(":")] if ":" in outer(group) else [""]
            type = self.rename(group[len(bound) + 1 if bound != [""] else 0 :], names)
            for name in bound:
                fresh = f"v{self.count}"
                self.count += 1
                names = {**names, name: fresh} if name else names
                found.append((fresh, type, tokens[index] == "["))
            index = end + 1
        return found, index + 1, names

    def telescope(self, tokens, names=None) -> tuple[list[Binder], str]:
        """The leading binders and hypotheses, and the conclusion."""
        names, found = names or {}, []
        while True:
            if tokens[0] == "∀":
                group, body, names = self.groups(tokens, 1, ",", names)
                found += group
                tokens = tokens[body:]
                continue
            depth, arrow = 0, None
            for index, token in enumerate(tokens):
                if depth == 0 and token in ("→", "∀", "fun"):
                    arrow = index if token == "→" else None
                    break
                depth += (token in CLOSING) - (token in CLOSING.values())
            if arrow is None:
                break
            left = tokens[:arrow]
            if left[0] == "(" and closing(left, 0) == len(left) - 1:
                left = left[1:-1]
            found.append((f"v{self.count}", self.rename(left, names), False))
            self.count += 1
            tokens = tokens[arrow + 1 :]
        rest = self.rename(tokens, names)
        binders = [
            Binder(
                name if any(
                    refers_to(text, name)
                    for text in [rest, *(type for _, type, _ in found[index + 1 :])]
                ) else "",
                type,
                instance,
            )
            for index, (name, type, instance) in enumerate(found)
        ]
        return binders, rest


def telescope(printed: str) -> tuple[list[Binder], str]:
    """The binders and the conclusion of a type that Lean printed."""
    binders, rest = Canonical().telescope(TOKEN.findall(printed))
    # Number again, since names of unused binders were counted but dropped.
    return Canonical().telescope(TOKEN.findall("".join(map(str, binders)) + rest))


def canonical(printed: str) -> str:
    binders, rest = telescope(printed)
    return "".join(map(str, binders)) + rest


def used_definitions(definitions: str, text: str) -> list[str]:
    """The declarations that `text` names, directly or through another."""
    declarations = split_declarations(definitions)
    used: set[int] = set()
    while True:
        grown = used | {
            index
            for index, (_, name, _) in enumerate(declarations)
            if name and refers_to(text, name)
        }
        if grown == used:
            return [declarations[index][2] for index in sorted(used)]
        used = grown
        text += "\n".join(declarations[index][2] for index in used)


def statement_hash(definitions: str, text: str) -> str:
    parts = [normalize(text), *map(normalize, used_definitions(definitions, text))]
    return hashlib.sha256("\n".join(parts).encode()).hexdigest()[:16]


def sections(output: str, text: str, names: list[str]) -> dict[str, str]:
    """The messages of `output` by the part of `text`, marked `-- <name>`,
    in which they occur."""
    line_of = {line: n for n, line in enumerate(text.split("\n"), 1)}
    starts = [(line_of[f"-- {name}"], name) for name in names]
    found = dict.fromkeys(names, "")
    for message in re.split(r"^(?=[^\n]*?\.lean:\d+:\d+:)", output, flags=re.M):
        match = re.match(r"[^\n]*?\.lean:(\d+):\d+:", message)
        if match:
            before = [name for line, name in starts if line <= int(match[1])]
            if before:
                found[before[-1]] += message
    return found


def elaborated(
    checker: LeanChecker, definitions: str, statements: dict[str, str], path: Path
) -> tuple[dict[str, str], dict[str, str]]:
    """The canonical type of each statement (`theorem <name> ...`) by name,
    and the errors of those that do not elaborate."""
    parts = [HEADER, definitions]
    for name, statement in statements.items():
        parts.append(
            f"-- {name}\n{statement} := by sorry\n{PRINTED}"
            f"example : type_of% @{name} := by\n"
            f"  try dsimp only [GE.ge, GT.gt]\n  trace_state\n  exact @{name}"
        )
    text = "\n\n".join(parts)
    result = checker.check_text(text, path)
    types, errors = {}, {}
    for name, output in sections(result.output, text, list(statements)).items():
        match = re.search(r"⊢ (.*?)(?=^\S*\.lean:\d|\Z)", output, flags=re.S | re.M)
        if match and ": error" not in output:
            types[name] = canonical(match[1])
        else:
            errors[name] = output or result.output
    return types, errors


# ── The monotone bound ─────────────────────────────────────────────────────


@dataclass(frozen=True)
class Bound:
    """A conclusion that compares a natural number with a numeral."""

    family: str  # the statement with `bound` in place of the numeral
    numeral: int
    upper: bool  # `E ≤ c` or `E < c`, rather than `c ≤ E` or `c < E`
    strict: bool

    def value(self, violation: int) -> int:
        """The value of E at a point that `violation` scores (search.lean)."""
        violation -= self.strict
        return self.numeral + (violation if self.upper else -violation)

    def refuted_by(self, value: int) -> bool:
        low, high = (self.numeral, value) if self.upper else (value, self.numeral)
        return low <= high if self.strict else low < high

    def condition(self, value: int) -> str:
        sides = ("bound", value) if self.upper else (value, "bound")
        return f"{sides[0]} {'≤' if self.strict else '<'} {sides[1]}"


def bound_of(text: str) -> Bound | None:
    binders, rest = telescope(text)
    for symbol, strict in (("@LE.le Nat instLENat ", False), ("@LT.lt Nat instLTNat ", True)):
        if not rest.startswith(symbol):
            continue
        for pattern, upper in ((rf"{NUMERAL}$", True), (rf"^{NUMERAL} ", False)):
            match = re.search(pattern, rest[len(symbol) :])
            if match:
                hole = "bound" if upper else "bound "
                conclusion = symbol + re.sub(pattern, hole, rest[len(symbol) :])
                prefix = "".join(map(str, binders))
                return Bound(prefix + conclusion, int(match[1]), upper, strict)
    return None


def family_text(name: str, bound: Bound, value: int, proof: str) -> str:
    """Lean text proving that every bound beyond `value` is false. `proof`
    derives `False` from `h`, the statement for the variable `bound`."""
    return (
        f"theorem {name} : ∀ bound : ℕ, {bound.condition(value)} →\n"
        f"    ¬ ({bound.family}) := by\n  intro bound hbound h\n  {proof}\n"
        f"#print axioms {name}"
    )


class RefutationStore:
    """Refuted statements by key, and refuted bounds by the key of their family."""

    def __init__(self):
        self.refuted: dict[str, str] = {}
        self.families: dict[str, tuple[str, int]] = {}

    def add(self, name: str, definitions: str, text: str, value: int | None = None):
        """`value` is that of a family proved in Lean (`family_text`)."""
        self.refuted[statement_hash(definitions, text)] = name
        bound = bound_of(text)
        if bound and value is not None:
            self.families[statement_hash(definitions, bound.family)] = (name, value)

    def match(self, definitions: str, text: str) -> tuple[str, str] | None:
        """How `text` is excluded (`key` or `family`), and by which lemma."""
        name = self.refuted.get(statement_hash(definitions, text))
        if name:
            return "key", name
        bound = bound_of(text)
        if bound:
            name, value = self.families.get(
                statement_hash(definitions, bound.family), ("", 0)
            )
            if name and bound.refuted_by(value):
                return "family", name
        return None


def certified(result, name: str) -> bool:
    """Whether `name` compiled on the standard axioms alone."""
    return nonstandard_axioms(result, name) == []
