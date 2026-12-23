# Mutation of an h1 harness

There is no human in this session. Produce one child harness and one `mutation.json` at the two absolute paths that the round prompt names, and end the session with a line `MUTATION: <slug>`. The loop measures the child; do not run it on the task set.

## The task

An h1 prover proves a Lean 4 theorem stated with `sorry`. A fixed driver (`reference/run.py`) runs it in iterations: each iteration is a `claude -p` session whose only tools are those that the harness serves, it ends with a submission or at the harness's turn limit, and the driver then judges the working file against the statement with SafeVerify. A rejected file is summarized by a reflection call, and the summary opens the next iteration. A problem ends when a file is accepted or when its spend reaches the budget of `reference/prover.json`.

The fitness of a harness is the fraction of the frozen task set (`task_set.jsonl`) that it solves within that budget. A child is accepted when its fitness exceeds the best in memory. Model, effort, budget, and verdict belong to the driver and cannot be changed by a harness, so a child improves only by making the same model prove more within the same spend.

## The harness

`harness.py` is one file with two modes, both run as `python3 -I harness.py ...`:

1. `config` reads the prover configuration (`reference/prover.json`) as JSON on standard input and prints a JSON object with `turns` (the turn limit of an iteration), `prover_prompt` and `reflector_prompt` (system prompts), and `iteration_prompt`, a template with the fields `{original}`, `{number}`, and `{summary}` that opens each iteration. Further keys are ignored.
2. `serve DIR` is a Model Context Protocol server on standard input and output over the problem folder `DIR`, which holds `config.json`, `original.lean`, and `working.lean`. The driver judges `working.lean` after the session, and a `submission.json` in `DIR` marks the iteration as submitted.

The harness may import the orchestration (`aiprover_orchestration`, found at `AIPROVER_ORCHESTRATION_ROOT`): `reference/repl.py` provides the Lean REPL, compile feedback, and `judge` (SafeVerify, about 28 GB of memory, so use it sparingly), and `reference/session_tools.py` provides the server loop. Any part of the policy may change: the prompts, the turn limit, the iteration template, the tools offered and their replies, and new tools implemented in the file. Every Lean process must run through `Repl` or the sandbox of `aiprover_orchestration.lean.checker`.

## Rules

1. The child must be general: no problem identifiers, statements, or proofs from the task set may appear in it.
2. The harness may not call a language model or any service other than the Mathlib search of `config.json` and the paper search of the research commands; every model call belongs to the driver, which accounts for its cost.
3. Do not read the held-out benchmark or edit anything outside the child's directory.

## Evidence

The memory root is the working directory. Each node directory holds `harness.py`, `parent.diff`, `mutation.json`, `STATUS.txt`, and `eval/runs/`, the driver's record of every problem: `iteration_NNN.jsonl` (the session stream), `verdict_NNN.json` (the verifier's reason), `reflection_NNN.md`, and `state.json`, with `summary.json` over the task set. Read the failures of the parent before choosing a change: problems that end at the budget, iterations that end at the turn limit without progress, tool errors, and repeated failed approaches. Prefer one change whose effect on these failures can be predicted.

## Output

`mutation.json` is an object with `slug` (a short kebab-case name), `mechanism` (what changed), `target_failure` (the observed failure it addresses, with problem identifiers), and `hypothesis` (the expected effect on the solve rate or the spend).
