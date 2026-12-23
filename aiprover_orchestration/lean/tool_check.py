"""`lean-check [--root DIR] FILE...`: the Lean check of an agent with Lean
tools (agents/common.py).

Each FILE must be a `.lean` file inside the working directory, a scratch Lake
project. Every Lean file of the project is checked for constructs that run
code; if none is found, the files are elaborated with `lake env lean` under
the sandbox of `sandbox.py`, which may write only in the project, on one of
the machine's Lean slots (`limits.py`).

With `--root DIR`, each FILE is a module below DIR (`DIR/Pkg/Base.lean` is
`Pkg.Base`), and its compiled module is saved in the project's build folder,
where a later check that imports it finds it, so that a package is checked
module by module without elaborating a module twice. Only `lean` runs; Lake
builds nothing, so the shared packages of the release stay untouched.

Run with `python3 -I`, so that nothing in the project or the environment is
imported in place of the orchestration's modules.
"""

import os
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from aiprover_orchestration.lean.checker import (  # noqa: E402
    executable_constructs,
    lean_command,
    run_lean,
)
from aiprover_orchestration.limits import (  # noqa: E402
    LEAN_CHECK_SLOT_SECONDS,
    LEAN_CHECK_WALL_SECONDS,
    TOOL_CHECK_SHARE,
)

CPU_SECONDS = 900
# The build folder of the project's own modules, on `lake env`'s search path.
BUILD = Path(".lake", "build", "lib", "lean")


# Reference material of a call (agents/common.py): a package library's views
# and the source. Lean files there are never elaborated: no target lies in them,
# and imports resolve to built modules only, which they are not.
REFERENCE = ("library", "source")


def project_files(project: Path) -> list[Path]:
    """The project's Lean files, outside its `.lake` directory and its
    reference material."""
    files = []
    for directory, subdirectories, names in os.walk(project):
        subdirectories[:] = [
            name
            for name in subdirectories
            if name != ".lake"
            and not (directory == str(project) and name in REFERENCE)
        ]
        files += [
            Path(directory) / name for name in names if name.endswith(".lean")
        ]
    return files


def module_command(target: Path, root: Path, project: Path) -> list[str]:
    """Elaboration of `target`, a module below `root`, that saves its
    compiled module in the project's build folder, which `lake env` puts on
    the search path."""
    olean = project / BUILD / target.relative_to(root).with_suffix(".olean")
    olean.parent.mkdir(parents=True, exist_ok=True)
    command = lean_command(target)
    return [*command[:-1], "-R", str(root), "-o", str(olean), str(target)]


def main(arguments: list[str]) -> None:
    project = Path.cwd().resolve()
    root = None
    if arguments[:1] == ["--root"] and len(arguments) > 1:
        root, arguments = (project / arguments[1]).resolve(), arguments[2:]
        if not root.is_dir() or not root.is_relative_to(project):
            sys.exit(f"lean-check: {root} is not a folder of the project")
    targets = [(project / argument).resolve() for argument in arguments]
    for target in targets:
        if target.suffix != ".lean" or not target.is_relative_to(project):
            sys.exit(f"lean-check: {target} is not a Lean file of the project")
        if target.relative_to(project).parts[0] in REFERENCE:
            sys.exit(f"lean-check: {target} is reference material, not checked")
        if not target.is_file():
            sys.exit(f"lean-check: {target} does not exist")
        if root and not target.is_relative_to(root):
            sys.exit(f"lean-check: {target} is not a module below {root}")
    if not targets:
        sys.exit("usage: lean-check FILE.lean...")
    for path in project_files(project):
        constructs = executable_constructs(path.read_text(errors="replace"))
        if constructs:
            sys.exit(
                f"lean-check: rejected {path.relative_to(project)}: "
                f"constructs that run code are not allowed "
                f"({', '.join(constructs)})"
            )
    # A module is compiled alone, since `lean` writes one module per call.
    commands = (
        [module_command(target, root, project) for target in targets]
        if root
        else [lean_command(*targets)]
    )
    for command in commands:
        ran = run_lean(
            command,
            project,
            LEAN_CHECK_WALL_SECONDS,
            cpu_seconds=CPU_SECONDS,
            # The agent is told of a busy machine, rather than left waiting.
            wait=LEAN_CHECK_SLOT_SECONDS,
            memory_share=TOOL_CHECK_SHARE,
        )
        if isinstance(ran, str):
            sys.exit(f"lean-check: {ran}")
        returncode, output = ran
        print(output, end="")
        if returncode:
            sys.exit(returncode)


if __name__ == "__main__":
    main(sys.argv[1:])
