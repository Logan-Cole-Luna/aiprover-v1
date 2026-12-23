"""Definitions compiled once and imported by the checks of a run."""

import tempfile
import unittest
from pathlib import Path
from unittest import mock

from aiprover_orchestration.lean import prelude

HEADER = "import Mathlib\nset_option autoImplicit false\n\n"


class TopLevelTest(unittest.TestCase):

    def test_carries_opens_outside_namespaces(self):
        text = "open Finset\nnamespace A\nopen Nat\nend A\nset_option maxRecDepth 900\n"
        carried, variable = prelude.top_level(text)
        self.assertEqual(carried, ["open Finset", "set_option maxRecDepth 900"])
        self.assertFalse(variable)

    def test_ignores_open_in(self):
        self.assertEqual(prelude.top_level("open Finset in\ndef a := 1\n")[0], [])

    def test_variable_only_at_top_level(self):
        self.assertTrue(prelude.top_level("variable (n : ℕ)\n")[1])
        self.assertFalse(prelude.top_level("section\nvariable (n : ℕ)\nend\n")[1])


class HeaderTest(unittest.TestCase):

    def setUp(self):
        prelude._built.clear()
        self.root = Path(tempfile.mkdtemp())

    def header(self, definitions: str) -> str | None:
        return prelude.compiled_header(
            HEADER, definitions, self.root, self.root / "src", 60
        )

    def test_imports_compiled_module_once(self):
        with mock.patch.object(prelude, "run_lean") as run:
            def compile_(command, *args):
                Path(command[command.index("-o") + 1]).write_text("")
                return 0, ""
            run.side_effect = compile_
            first = self.header("open Finset\ndef a : ℕ := 1")
            second = self.header("open Finset\ndef a : ℕ := 1")
        self.assertEqual(run.call_count, 1)
        self.assertEqual(first, second)
        lines = first.splitlines()
        self.assertEqual(lines[0], "import Mathlib")
        self.assertTrue(lines[1].startswith(f"import {prelude.PACKAGE}.P"))
        self.assertIn("open Finset", lines)

    def test_rejected_definitions_are_repeated(self):
        with mock.patch.object(prelude, "run_lean", return_value=(1, "error")):
            self.assertIsNone(self.header("def a : ℕ := oops"))
        self.assertEqual(list(self.root.rglob("*.olean")), [])

    def test_text_that_changes_across_imports_is_not_compiled(self):
        with mock.patch.object(prelude, "run_lean") as run:
            self.assertIsNone(self.header("variable (n : ℕ)\ndef a := n"))
            self.assertIsNone(self.header("private def a : ℕ := 1"))
        run.assert_not_called()


if __name__ == "__main__":
    unittest.main()
