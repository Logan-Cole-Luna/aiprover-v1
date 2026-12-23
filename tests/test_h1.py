"""The text handling of the h1 reproduction (aiprover_orchestration/h1), which
needs no Lean: headers, loose edits, feedback, and the record a reflection reads."""

import json
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from aiprover_orchestration.h1.harness import Tools, matches
from aiprover_orchestration.h1 import run
from aiprover_orchestration.h1.repl import Repl, complete, feedback, judge, split_header
from aiprover_orchestration.h1.run import HARNESS, RECORD_CHARS, policy, record
from aiprover_orchestration.paths import ROOT, TEMP_DIR, TRAINING_DIR

FILE = "import Mathlib\n\ntheorem two : 1 + 1 = 2 := by\n  sorry\n"


class TestH1(unittest.TestCase):
    def test_header_is_blanked_so_positions_hold(self):
        header, body = split_header(FILE)
        self.assertEqual(header, "import Mathlib\n")
        self.assertEqual(body.splitlines()[2], FILE.splitlines()[2])
        self.assertNotIn("import", body)

    def test_edits_match_exactly_then_loosely(self):
        self.assertEqual(len(matches(FILE, "sorry")), 1)
        loose = matches(FILE, "1 + 1 =   2 :=\nby")
        self.assertEqual([m.group() for m in loose], ["1 + 1 = 2 := by"])
        self.assertEqual(matches(FILE, "absent"), [])

    def test_feedback_lists_errors_and_goals(self):
        reply = {"messages": [{"severity": "warning", "pos": {"line": 3, "column": 8},
                               "data": "declaration uses `sorry`"}],
                 "sorries": [{"pos": {"line": 4, "column": 2}, "goal": "⊢ 1 + 1 = 2"}]}  # fmt: skip
        self.assertIn("open goal (sorry) at line 4", feedback(reply))
        self.assertFalse(complete(reply))
        self.assertTrue(complete({"messages": [], "sorries": []}))
        self.assertEqual(feedback({}), "No errors and no open goals.")
        self.assertFalse(complete({"message": "Unknown environment."}))
        self.assertIn("Unknown environment.", feedback({"message": "Unknown environment."}))

    def test_a_repl_that_cannot_start_is_stopped_and_its_verdict_unavailable(self):
        TEMP_DIR.mkdir(exist_ok=True)
        with tempfile.TemporaryDirectory(dir=TEMP_DIR) as folder:  # no Lean project
            repl = Repl(Path(folder), "import Mathlib\n")
            with self.assertRaises(RuntimeError):
                repl.check("", 30)
            self.assertIsNone(repl.process)
            verdict = judge(FILE, FILE.replace("sorry", "rfl"), Path(folder), {"file_timeout": 30})
            self.assertTrue(verdict["unavailable"])
            self.assertFalse(verdict["accepted"])

    def test_the_driver_resumes_each_step_and_stops_a_problem_on_its_error(self):
        config = {"budget_usd": 5, "policy": {}}
        problem = {"id": "p", "formal_statement": FILE}
        verdicts = []

        def verdict_of(folder, problem, config, number):
            path = folder / f"verdict_{number:03}.json"
            if not path.exists():
                path.write_text(json.dumps(verdicts.pop(0)))
            return json.loads(path.read_text())

        def reflect(folder, problem, config, state):
            return reflections.pop(0)

        def session(folder, problem, config, state):
            (folder / f"iteration_{state['iterations'] + 1:03}.jsonl").write_text("")
            return {"cost_usd": 1.0, "turns": 3, "error": "", "limit": "turns"}

        rejected = {"accepted": False, "unavailable": False, "forced": True, "reason": "", "file": FILE}
        TEMP_DIR.mkdir(exist_ok=True)
        with tempfile.TemporaryDirectory(dir=TEMP_DIR) as folder, \
                mock.patch.multiple(run, verdict_of=verdict_of, reflect=reflect, session=session,
                                    wait_for_reset=mock.DEFAULT, log=mock.DEFAULT) as patched:  # fmt: skip
            folder = Path(folder)
            verdicts.append(rejected)
            reflections = [("", 0.1, "5-hour limit reached"), ("", 0.0, "overloaded")]
            state = run.solve(problem, config, folder)
            self.assertEqual(patched["wait_for_reset"].call_count, 1)
            self.assertEqual((state["iterations"], state["error"]), (1, "reflection failed: overloaded"))
            verdicts.append(rejected | {"accepted": True})
            reflections = [("Summary.", 0.1, "")]
            folder.joinpath("reflection_001.md").unlink(missing_ok=True)
            state = run.solve(problem, config, folder)
            self.assertEqual((state["solved"], state["iterations"], state["error"]), (True, 2, ""))
            self.assertEqual(state["summary"], "Summary.")
            self.assertAlmostEqual(state["cost_usd"], 2.2)

    def test_record_keeps_calls_and_cuts_the_middle(self):
        events = [{"type": "assistant", "message": {"content": [
                      {"type": "text", "text": "Plan."},
                      {"type": "tool_use", "name": "mcp__h1__edit_working_file", "input": {"old_string": "sorry"}}]}},
                  {"type": "user", "message": {"content": [
                      {"type": "tool_result", "content": [{"type": "text", "text": "No errors"}]}]}},
                  {"type": "result"}]  # fmt: skip
        text = record("\n".join(map(json.dumps, events)))
        self.assertEqual(text.splitlines()[0], "Prover: Plan.")
        self.assertIn('Call edit_working_file: {"old_string": "sorry"}', text)
        self.assertIn("Result: No errors", text)
        long = json.dumps({"type": "assistant", "message": {"content": [{"type": "text", "text": "x" * 4000}]}})
        self.assertLess(len(record("\n".join([long] * 100))), RECORD_CHARS + 100)

    def test_the_driver_reads_the_policy_of_a_harness(self):
        rules = policy(HARNESS, {"release": "v4.28.0"})
        self.assertGreater(rules["turns"], 0)
        prompt = rules["iteration_prompt"].format(original=FILE, number=1, summary="None.")
        self.assertIn(FILE, prompt)
        self.assertTrue(rules["prover_prompt"] and rules["reflector_prompt"])

    def test_research_tools_work_in_the_scratch_folder_and_are_optional(self):
        config = {"release": "v4.28.0"}
        research = config | {"research": {"paper_search": True, "sat_search": True}}
        self.assertNotIn("sat-solve", policy(HARNESS, config)["prover_prompt"])
        self.assertIn("sat-solve <file>", policy(HARNESS, research)["prover_prompt"])
        TEMP_DIR.mkdir(exist_ok=True)
        with tempfile.TemporaryDirectory(dir=TEMP_DIR) as folder:
            def tools(settings):
                Path(folder, "config.json").write_text(json.dumps(settings))
                return Tools(Path(folder), Path(folder))

            for name in ("original.lean", "working.lean"):
                Path(folder, name).write_text(FILE)
            names = lambda served: {tool["name"] for tool in served.tools()}
            self.assertNotIn("sat_solve", names(tools(config)))
            served = tools(research)
            self.assertLessEqual({"paper_search", "sat_solve", "ff_points", "python3", "write_file"}, names(served))
            self.assertNotIn("lean_check", names(served))
            with self.assertRaises(PermissionError):
                served.call("write_file", {"path": "../working.lean", "content": ""})
            with self.assertRaises(PermissionError):
                served.call("edit_working_file", {"old_string": "sorry", "new_string_file": "../original.lean"})
            served.replace = lambda text: text
            served.call("write_file", {"path": "p.lean", "content": "import Mathlib\n\nnorm_num\n"})
            edited = served.call("edit_working_file", {"old_string": "sorry", "new_string_file": "p.lean"})
            self.assertEqual(edited, FILE.replace("sorry", "norm_num"))


@unittest.skipUnless((TRAINING_DIR / "rlhevo_training" / "harness_evolution").is_dir(), "AIProver-Training is absent")
class TestEvolve(unittest.TestCase):
    def test_a_child_is_measured_only_when_it_changed_and_serves_and_the_task_set_is_sealed(self):
        from aiprover_orchestration.h1 import evolve

        memory = evolve.memory

        config = json.loads((ROOT / "configs/h1/evolve.json").read_text()) | {"problems": 1}
        prover = json.loads((ROOT / config["prover"]).read_text())
        TEMP_DIR.mkdir(exist_ok=True)
        with tempfile.TemporaryDirectory(dir=TEMP_DIR) as folder:
            evolve.initialize(config, Path(folder) / "memory")
            cfg = evolve.settings(config, Path(folder) / "memory")
            seed = memory.scan(cfg).seed
            child = memory.create_node(cfg, parent=seed, round_no=1, harness_text=seed.harness_path.read_text())
            self.assertIn("equals", evolve.refusal(child, seed, prover))
            changed = seed.harness_path.read_text().replace("TURNS = 50", "TURNS = 60")
            child.harness_path.write_text(changed)
            self.assertIn("mutation.json", evolve.refusal(child, seed, prover))
            child.mutation_path.write_text(json.dumps({"slug": "more-turns"}))
            self.assertEqual(evolve.refusal(child, seed, prover), "")
            child.harness_path.write_text(changed.replace("def tools(self)", "def listed(self)"))
            self.assertIn("listed no tools", evolve.refusal(child, seed, prover))
            evolve.verify_seal(memory.scan(cfg))
            tasks = Path(folder) / "memory" / evolve.TASKS
            tasks.write_text(tasks.read_text().replace("sorry", "trivial"))
            with self.assertRaises(RuntimeError):
                evolve.verify_seal(memory.scan(cfg))


if __name__ == "__main__":
    unittest.main()
