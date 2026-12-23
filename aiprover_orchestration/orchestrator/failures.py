"""Typed failures of proof attempts, with the evidence that supports them.

A failure excludes a region of the search: a false statement, a computation
that cannot finish, or premises that do not imply the goal. Evidence that Lean
or a measurement has checked may exclude work, whereas an argument by a model
only lowers its priority.
"""

import re
from dataclasses import dataclass, field

from .structures import statement_key

KINDS = (
    "false_statement",
    "infeasible_computation",
    "insufficient_premises",
    "missing_declaration",
    "unsuitable_encoding",
    "other",
)
# From strongest to weakest.
EVIDENCE = ("lean", "measured", "computed", "argued")


@dataclass(frozen=True)
class Failure:
    kind: str  # one of KINDS
    lemma: str
    statement: str
    evidence: str  # one of EVIDENCE
    reason: str
    # What supports the failure, such as a counterexample or measured times.
    witness: dict = field(default_factory=dict, hash=False)

    def __post_init__(self):
        if self.kind not in KINDS or self.evidence not in EVIDENCE:
            raise ValueError(f"unknown failure: {self.kind}, {self.evidence}")

    @property
    def excludes(self) -> bool:
        """Whether the evidence may exclude work, rather than discourage it."""
        return self.evidence in ("lean", "measured")


# ── Kinds from text ────────────────────────────────────────────────────────

# Escalation actions that carry out the response to a kind. A verified proof
# answers every kind but a false statement, and `other` prescribes nothing.
RESPONSES = {
    "false_statement": {"refute", "restate"},
    "infeasible_computation": {"split", "restate", "proof"},
    "insufficient_premises": {"split", "restate", "proof"},
    "missing_declaration": {"split", "proof"},
    "unsuitable_encoding": {"restate", "proof"},
}


def answered(kind: str, action: str) -> bool:
    """Whether an escalation's action is a response to the kind."""
    return kind not in RESPONSES or action in RESPONSES[kind]


_FALSE = re.compile(
    r"\b(?:is|are|appears?|looks?)\s+(?:to be\s+)?(?:\w+\s+){0,2}\**false\b"
    r"|\bcannot both hold\b",
    re.I,
)
_NOT_FALSE = re.compile(
    r"\b(?:no|not|none|neither|never|nothing)\b[^.;:,]*\bfalse\b"
    r"|\b(?:if|whether|unless|may|could|might|in that case)\b[^.;:]*\bfalse\b"
    r"|\bfalse\b[^.;:]*\b(?:if|resolved|removed)\b",
    re.I,
)
_HEDGED = re.compile(r"\b(?:probably|likely|appears?|looks?|seems?)\b", re.I)
_SUBJECT = re.compile(r"\b(?:the|this) (?:lemma|statement|theorem)\b", re.I)
_KIND_PATTERNS = {
    "infeasible_computation": (
        r"\binfeasible\b|\bbrute[- ]force\b[^.]{0,80}\b(?:out of reach|beyond"
        r"|cannot|can't|impossible|fails|over)|\bout of (?:reach|memory)\b"
        r"|\b(?:too|far too|is) (?:big|large|heavy|many|slow)\b[^.]{0,60}"
        r"\b(?:decide|kernel|nodes|check|enumerat\w*)"
        r"|\bdecide\b`?[^.]{0,60}\b(?:cannot|can't|impossible"
        r"|too (?:slow|heavy|large)|infeasible|ran out)"
        r"|\b(?:cannot|can't)\b[^.]{0,40}\bdirectly at its current size"
        r"|\bbad_alloc\b|\bpairs, so\b"
    ),
    "insufficient_premises": (
        r"\b(?:missing|lacks?|needs?|requires?)\b[^.]{0,60}"
        r"\b(?:lemma|hypothes[ie]s|premise|assumption|injectivity)\b"
        r"|\bavailable lemmas?\b[^.]{0,60}\b(?:alone|not|don't|do not|gives?"
        r"|suppl\w*|closes?)\b|\bdoes(?:n't| not) (?:follow|close)\b"
        r"|\bnot (?:a formal consequence|implied|derivable)\b"
        r"|\bunder-hypothesized\b"
    ),
    "missing_declaration": (
        r"\b(?:unknown|nonexistent|non-existent|hallucinated) "
        r"(?:constant|identifier|names?|lemmas?|declarations?)\b"
        r"|\b(?:doesn't|does not|do not|don't) exist\b"
        r"|\bmathlib (?:has|contains|lacks)(?: no)?\b"
        r"|\bno (?:direct |such )?mathlib (?:lemma|theorem|declaration)\b"
    ),
    "unsuitable_encoding": (
        r"\bencoding\b[^.]{0,60}\b(?:wrong|unsuitable|bad|awkward|obstacle"
        r"|blocks?)\b|\bdefinitions? (?:is|are) (?:wrong|unsuitable)\b"
    ),
}
_KIND_RULES = {
    kind: re.compile(pattern, re.I)
    for kind, pattern in _KIND_PATTERNS.items()
}
_ENVIRONMENT = re.compile(
    r"object file .* does not exist|missing `?Mathlib\.olean|environment failure"
)


def false_lemmas(text: str, lemma: str, known=()) -> dict[str, bool]:
    """The lemmas that `text` calls false, and whether only with a hedge:
    those of `known` named before the word, or `lemma` if "the lemma" or
    "the statement" stands closer to it. A claim about anything else,
    such as a prover's shortcut, is not a failure of a stated lemma, and
    sentences that deny, suppose, or retract a claim do not count."""
    found: dict[str, bool] = {}
    for sentence in re.split(r"(?<=[.;!?])\s+|\n+", text):
        claim = _FALSE.search(sentence)
        if not claim or _NOT_FALSE.search(sentence):
            continue
        subject = sentence[: claim.start()]
        names = [
            match
            for match in re.finditer(r"`([^`\s]+)`", subject)
            if match[1] in known or match[1] == lemma
        ]
        itself = _SUBJECT.search(subject)
        if itself and lemma and not (
            names and names[-1].start() > itself.start()
        ):
            names = [lemma]
        else:
            names = [match[1] for match in names]
        if "both hold" in claim[0]:
            names = names[-1:]  # One of the two is false.
        for name in names:
            hedge = bool(_HEDGED.search(sentence))
            found[name] = found.get(name, True) and hedge
    return found


def kinds_in(text: str) -> list[str]:
    """The kinds other than a false statement that an informal account of a
    failure supports, in the order in which the text states them; `other`
    alone if there is none or the environment failed."""
    flat = " ".join(text.split())
    if _ENVIRONMENT.search(flat):
        return ["other"]
    found = {}
    for kind, rule in _KIND_RULES.items():
        if match := rule.search(flat):
            found[kind] = match.start()
    return sorted(found, key=found.get) or ["other"]


# ── Equal statements ───────────────────────────────────────────────────────

_TOKEN = re.compile(r"[^\W\d][\w'.!?₀-₉]*|\d+|\S")
_BINDER = re.compile(
    r"[({\[⦃]\s*([^\W\d][^:(){}\[\]⦃⦄]*?)\s*:(?!=)"
    r"|(?:∀|∃!?|λ|fun|∑|∏|⋃|⋂)\s*([^\W\d][^,:(){}\[\]∈↦⊆≤<]*?)\s*(?:,|:|∈|↦|=>|⊆|≤|<)"
)


def renamed_key(statement: str, numerals: bool = True) -> str:
    """`statement_key` up to the names of bound variables. It is textual:
    binders are numbered in order of occurrence, so that statements equal
    only after elaboration keep different keys. Without `numerals`, every
    numeral becomes a hole, and instances of one family share a key."""
    key = statement_key(statement)
    number: dict[str, str] = {}
    for match in _BINDER.finditer(key):
        for name in (match.group(1) or match.group(2)).split():
            number.setdefault(name, f"v{len(number)}")
    tokens = []
    for token in _TOKEN.findall(key):
        head, dot, rest = token.partition(".")
        if head in number:
            token = number[head] + dot + rest
        elif not numerals and token.isdigit():
            token = "#"
        tokens.append(token)
    return " ".join(tokens)
