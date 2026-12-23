"""Tests of the typed failures (`orchestrator/failures.py`)."""

import unittest

from aiprover_orchestration.orchestrator.failures import (
    Failure,
    answered,
    false_lemmas,
    kinds_in,
    renamed_key,
)


class FalseLemmas(unittest.TestCase):
    def test_denials_and_retractions_are_no_claims(self):
        for text in (
            "I found no false lemma.",
            "**False lemma `a`: resolved.** None of the new ones looks false.",
            "If `a` holds, then `b` is false.",
            "The lemma may even be false.",
            "It may be false. In that case `a` is false.",
        ):
            self.assertEqual(false_lemmas(text, "a", {"a", "b"}), {}, text)

    def test_claims_name_their_lemmas(self):
        known = {"a", "b", "c"}
        self.assertEqual(
            false_lemmas("**1. `a` and `b` are false, and `c` is empty.**",
                         "", known), {"a": False, "b": False})
        self.assertEqual(
            false_lemmas("One of them, `b`, is **false as stated**.", "a",
                         known), {"b": False})
        self.assertEqual(
            false_lemmas("`a` and `b` cannot both hold.", "", known),
            {"b": False})

    def test_the_nearer_subject_is_meant(self):
        text = "`b` cannot be applied and the statement is likely false."
        self.assertEqual(false_lemmas(text, "a", {"b"}), {"a": True})

    def test_a_shortcut_is_no_lemma(self):
        text = "The solver used `x ≤ y`, which is false in general."
        self.assertEqual(false_lemmas(text, "a", {"a"}), {})


class Kinds(unittest.TestCase):
    def test_kinds_in_order_of_statement(self):
        self.assertEqual(
            kinds_in("There are 10^14 pairs, so `decide` cannot do this. It "
                     "needs a structural lemma."),
            ["infeasible_computation", "insufficient_premises"])
        self.assertEqual(
            kinds_in("It used the unknown constant `Nat.foo`."),
            ["missing_declaration"])
        self.assertEqual(kinds_in("The session timed out."), ["other"])

    def test_a_broken_environment_has_no_other_kind(self):
        self.assertEqual(
            kinds_in("object file 'Mathlib.olean' does not exist"), ["other"])

    def test_answers(self):
        self.assertTrue(answered("infeasible_computation", "split"))
        self.assertFalse(answered("infeasible_computation", "retry"))
        self.assertFalse(answered("false_statement", "proof"))
        self.assertTrue(answered("other", "retry"))

    def test_only_checked_evidence_excludes(self):
        self.assertTrue(Failure("other", "a", "", "lean", "").excludes)
        self.assertFalse(Failure("other", "a", "", "argued", "").excludes)


class RenamedKey(unittest.TestCase):
    first = "theorem a (X : Finset F) (hX : X.card = 13) : lines X ≤ 14"

    def test_bound_names_do_not_matter(self):
        other = "theorem b (S : Finset F) (h : S.card = 13) : lines S ≤ 14"
        self.assertEqual(renamed_key(self.first), renamed_key(other))
        self.assertEqual(renamed_key("theorem a : ∀ x y, x < y + z"),
                         renamed_key("theorem a : ∀ n m, n < m + z"))

    def test_numerals_and_free_names_matter(self):
        larger = self.first.replace("14", "16")
        self.assertNotEqual(renamed_key(self.first), renamed_key(larger))
        self.assertEqual(renamed_key(self.first, numerals=False),
                         renamed_key(larger, numerals=False))
        self.assertNotEqual(renamed_key(self.first),
                            renamed_key(self.first.replace("lines", "cubes")))


if __name__ == "__main__":
    unittest.main()
