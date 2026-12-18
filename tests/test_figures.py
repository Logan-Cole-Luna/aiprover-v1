"""Shared rules of the generated documents: the figure and style rules every
writing prompt carries, the check of figures by the reviewer, the preamble
that draws them, and the fallback that keeps a document whose drawing does not
compile."""

import shutil
import tempfile
import unittest
from pathlib import Path

from aiprover_orchestration.orchestrator import prompts
from aiprover_orchestration.orchestrator.reports.report import (
    DRAWING_OMITTED,
    PREAMBLE,
    LatexBuilder,
    ReportText,
    compile_latex,
    forbidden_latex,
)

FIGURE = (
    "\\begin{figure}[ht]\\centering\n\\begin{tikzpicture}\n"
    "\\node[head] at (0.6,1.75) {A cap};\n"
    "\\foreach \\x in {0,1,2}{\\node[op] at (0.6*\\x,0) {};}\n"
    "\\node[pt] at (0,0) {}; \\draw[ln] (0,0) -- (1.2,0);\n"
    "\\node[sub] at (0.6,-0.5) {$L(X)=0$};\n"
    "\\end{tikzpicture}\n\\caption{An instance.}\\label{fig:cap}\n\\end{figure}\n"
    "As \\cref{fig:cap} shows, the claim holds."
)
# The writer's reply to a repair request: the same text.
REPLY = f"<title>T</title><abstract>A</abstract><macros></macros><body>{FIGURE}</body>"
WRITERS = ("INFORMAL", "INFORMAL_REFUTATION", "REPORT", "PAPER", "PROPOSAL")
CHECKS = ("INFORMAL_CHECK", "REPORT_CHECK", "PAPER_CHECK", "PROPOSAL_CHECK")


class Builder(LatexBuilder):
    """A builder whose compiler fails on every drawing."""

    phase = "test"

    def problems(self, text):
        return forbidden_latex(text)

    def documents(self, text):
        return [text.body]

    def compile(self, document):
        return ("tikzpicture" not in document, "! drawing failed")


class FiguresTest(unittest.TestCase):
    def test_every_writing_prompt_carries_the_figure_rules(self):
        for name in WRITERS:
            template = getattr(prompts, f"{name}_TEMPLATE")
            self.assertNotIn("{figure_rules}", template, name)
            self.assertIn("figure with tikzpicture", template, name)
            self.assertIn("Style of figures", template, name)
            # The rules survive formatting with single braces.
            filled = template.replace("{", "{{").replace("}", "}}")
            self.assertIn("\\begin{figure}", filled.format().replace("{{", "{"))

    def test_every_writing_prompt_carries_the_style_rules(self):
        for name in WRITERS:
            template = getattr(prompts, f"{name}_TEMPLATE")
            self.assertNotIn("{style_rules}", template, name)
            self.assertIn("Explain where every number comes from", template, name)

    def test_the_reviewer_checks_every_figure(self):
        for name in CHECKS:
            self.assertIn("every figure", getattr(prompts, f"{name}_TEMPLATE"), name)

    def test_a_tikz_library_may_not_be_loaded_by_the_writer(self):
        text = ReportText("T", "A", "", "\\usetikzlibrary{external}")
        self.assertTrue(forbidden_latex(text))
        self.assertFalse(forbidden_latex(ReportText("T", "A", "", FIGURE)))

    def test_a_failing_drawing_costs_the_drawing_and_keeps_its_caption(self):
        builder = Builder()
        text = ReportText("T", "A", "", FIGURE)
        result, ok, _ = builder._compile_with_repairs(
            text, lambda prompt, role, phase: REPLY, "repair"
        )
        self.assertTrue(ok)
        self.assertNotIn("tikzpicture", result.body)
        self.assertIn(DRAWING_OMITTED, result.body)
        self.assertIn("\\label{fig:cap}", result.body)
        self.assertIn("\\cref{fig:cap}", result.body)
        self.assertTrue(builder.drawings_removed)

    @unittest.skipUnless(shutil.which("pdflatex"), "pdflatex not installed")
    def test_the_preamble_draws_a_figure_in_the_figure_style(self):
        document = f"{PREAMBLE}\\begin{{document}}\n{FIGURE}\n\\end{{document}}\n"
        with tempfile.TemporaryDirectory() as folder:
            ok, errors = compile_latex(Path(folder), "figure", document)
            self.assertTrue(ok, errors)
            self.assertTrue((Path(folder) / "figure.pdf").exists())

    @unittest.skipUnless(shutil.which("pdflatex"), "pdflatex not installed")
    def test_a_reference_names_the_kind_of_the_cited_statement(self):
        kinds = ("theorem", "lemma", "proposition", "conjecture", "definition", "remark")
        body = "".join(
            f"\\begin{{{kind}}}\\label{{x:{kind}}} S. \\end{{{kind}}}\n\\typeout{{CITED \\csname r@x:{kind}@cref\\endcsname}}\n"
            for kind in kinds
        )
        document = f"{PREAMBLE}\\begin{{document}}\n{body}\\end{{document}}\n"
        with tempfile.TemporaryDirectory() as folder:
            ok, errors = compile_latex(Path(folder), "references", document)
            self.assertTrue(ok, errors)
            log = (Path(folder) / "references.log").read_text()
        for kind in kinds:
            self.assertIn(f"CITED {{[{kind}]", log)


if __name__ == "__main__":
    unittest.main()
