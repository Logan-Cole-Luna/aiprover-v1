"""A run's definitions compiled once, as a module that its checks import.

Every check of a lemma repeats the run's definitions, which hold a file
library together with its proofs. Elaborating them again in each check can
take most of the check's time limit: in one recorded run, 248 s of processor
time and 27 GB of memory per check, against a limit of 300 s. A check that
imports the compiled definitions elaborates only its own text.

The module is named by the hash of its text and written under the Lake
workspace's build folder, so that runs with the same definitions share it.
Lines that an import does not carry over are repeated in the check: the
`open` and `set_option` commands outside any namespace or section. Text with a
`variable` command outside any namespace or section, or with `private`,
`local`, or `scoped` declarations, is not compiled, since its meaning would
change across an import; its checks repeat the definitions as before.
"""

import hashlib
import os
import re
import threading
from pathlib import Path

from .checker import executable_constructs, lean_megabytes, run_lean

PACKAGE = "AIProverRun"
OLEANS = Path(".lake", "build", "lib", "lean")
_NOT_PORTABLE = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:private|local|scoped)\b", re.M)
_SCOPE = re.compile(r"^(namespace|section|end)\b")
_CARRIED = re.compile(r"^(open|set_option)\b")
_lock = threading.Lock()
_built: dict[str, str | None] = {}


def top_level(text: str) -> tuple[list[str], bool]:
    """The `open` and `set_option` lines of `text` outside any namespace or
    section, and whether a `variable` line lies there as well."""
    depth, carried, variable = 0, [], False
    for line in text.splitlines():
        scope = _SCOPE.match(line)
        if scope:
            depth += -1 if scope.group(1) == "end" else 1
        elif depth == 0 and _CARRIED.match(line) and not line.rstrip().endswith(" in"):
            carried.append(line)
        elif depth == 0 and line.startswith("variable"):
            variable = True
    return carried, variable


def compiled_header(
    header: str, definitions: str, workspace: Path, sources: Path, timeout: int
) -> str | None:
    """The beginning of a check file that imports `header` and `definitions`
    compiled as one module, which is built on the first call; None if the
    text cannot be compiled or would change its meaning across an import.
    `sources` is a folder of the run, where the module's source is written."""
    text = f"{header}{definitions}\n"
    carried, variable = top_level(definitions)
    if variable or _NOT_PORTABLE.search(definitions) or executable_constructs(text):
        return None
    module = "P" + hashlib.sha256(text.encode()).hexdigest()[:16]
    with _lock:
        if module not in _built:
            _built[module] = _build(text, module, Path(workspace), Path(sources), timeout)
        if not _built[module]:
            return None
    imports = [line for line in header.splitlines() if line.startswith("import")]
    rest = [line for line in header.splitlines() if not line.startswith("import")]
    lines = [*imports, f"import {PACKAGE}.{module}", *rest, *carried]
    return "\n".join(lines) + "\n\n"


def _build(text: str, module: str, workspace: Path, sources: Path, timeout: int) -> str:
    """Compile `text` as `PACKAGE.module`; the module's name, or "" if Lean
    rejects it. The compiled file is renamed into place, so that concurrent
    builds of the same module never leave a partial one."""
    olean = workspace / OLEANS / PACKAGE / f"{module}.olean"
    if olean.exists():
        return module
    source = sources / PACKAGE / f"{module}.lean"
    source.parent.mkdir(parents=True, exist_ok=True)
    olean.parent.mkdir(parents=True, exist_ok=True)
    source.write_text(text)
    partial = olean.with_suffix(f".{os.getpid()}.part")
    command = ["lake", "env", "lean", f"-M{lean_megabytes()}",
               "-R", str(sources), "-o", str(partial), str(source)]
    ran = run_lean(command, workspace, timeout, [sources])
    if isinstance(ran, str) or ran[0] != 0 or not partial.exists():
        partial.unlink(missing_ok=True)
        return ""
    os.replace(partial, olean)
    return module
