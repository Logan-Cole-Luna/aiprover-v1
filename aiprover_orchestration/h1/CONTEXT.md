# h1

This package reproduces h1 (arXiv:2610.35962), a prover that works in one agentic loop over a persistent Lean file, with verifier feedback and reflection between iterations, and no decomposition or search structure. It serves as a baseline for the orchestration, and the harness search of AIProver-Training (HarnessEvolve) evolves its policy with the model held fixed.

| Module | Responsibility |
| --- | --- |
| `harness.py` | The policy, the only file that the search changes: the prompts, the turn limit, the opening of an iteration, and the Model Context Protocol server of tools over the working file |
| `repl.py` | The trusted Lean side: a persistent Lean REPL, compile feedback, and `judge`, the verdict of SafeVerify on a file |
| `run.py` | The driver: iterations as `claude -p` sessions with only the harness's tools, the verdict on the working file after every iteration, reflections, budgets, usage limits, and resumption from the files of each step |
| `evolve.py` | The harness search: HarnessEvolve's memory tree, parent selection, and isolated mutator session over `harness.py`, with `run.py` measuring every node on a frozen task set |
| `mutator.md` | The system prompt of the mutator session |

With `research` in the prover configuration, the tool server also offers the research commands of the orchestration's agents, chosen as for a project session (`orchestrator/project_tasks.py`): `paper-search`, `sat-solve`, `ff-points`, the computer algebra programs that the site has, and confined Python, together with file tools. Their notes extend the prover's system prompt. Without `research`, the session has only the tools of the paper.

The package depends on `agents`, `lean`, `limits.py`, `paths.py`, `utils`, `orchestrator/trace.py` (usage limits), and `orchestrator/project_tasks.py` (research commands), and `evolve.py` on the `hevo` package of AIProver-Training (`paths.TRAINING_DIR`). No other package imports it.

A change must preserve the following invariants. First, a problem counts as solved only when SafeVerify (`lean/safeverify.py`) accepts its working file against the dataset's statement, judged by the driver, never by the harness or on the model's word. Second, the model, the effort, the budget, and the cost accounting belong to the driver, so that every harness of a search is measured under the same conditions. Third, a verifier that runs out of memory and a usage limit of the account are errors of the run, not rejections of the proof. Fourth, every Lean process runs under `lean/sandbox.py` on a slot of `limits.LEAN`, every research command under the memory bound `limits.session_megabytes`, and the REPL releases its slot before the verifier takes one. Fifth, the file tools and research commands write only in the problem's `scratch/` folder, so that the working file changes only through `edit_working_file` and `submit_working_file`, which check it. Finally, the state of a problem and of a search lies on disk in its results folder, so that a rerun continues it: `state.json` and, for every iteration, its stream, `verdict_NNN.json`, and `reflection_NNN.md`, from which a rerun resumes at the first step without a result, judging again a verdict that was unavailable.

Errors are confined as follows. A failed session, reflection, or verifier stops its problem with `error` in its state and the run continues with the next problem; a rerun retries it. A REPL that cannot import the statement's header is stopped at once and makes the verdict unavailable, whereas a timeout or crash on the working file is a rejection. The session runs as a process group (`utils.processes.run_group`) that a timeout or a stopped driver ends with SIGTERM, and the tool server ends on SIGINT or SIGTERM through its cleanup, which kills the REPL. Since the REPL runs in a session of its own and reads the end of its input only between requests, each REPL also has a guard (`utils.processes.guard_group`) that kills its process group once the driver or server that started it is gone, however that process ends, so that a killed driver never leaves a REPL beside the next Lean process.

The relevant test is `test_h1`.
