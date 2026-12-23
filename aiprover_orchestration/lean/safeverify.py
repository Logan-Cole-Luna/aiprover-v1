"""SafeVerify (https://github.com/GasStationManager/SafeVerify): the check that
a submission proves the declarations of a target file. Both files are compiled,
their declarations are replayed through the kernel, every target declaration
must reappear with its name, kind, and type (and its body, for a definition
without `sorry`), and the submission may use only the standard axioms.

    python -m aiprover_orchestration.lean.safeverify RELEASE

builds the checker for an installed Lean RELEASE, from its sources at COMMIT,
with a lakefile that drops the Mathlib requirement its sources do not use.
"""

import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

from ..limits import lean_address_megabytes
from ..paths import DEFAULT_LEAN_RELEASE, STATE_DIR
from .checker import communicate, executable_constructs, sandboxed
from .releases import directory
from .sandbox import ELAN_HOME

REPOSITORY = "https://github.com/GasStationManager/SafeVerify"
# The revision this checkout was tested with.
COMMIT = "b291b588a53999a7e837dda61c7dbfe8c550c814"
SOURCES = ("Main.lean", "SafeVerify.lean", "SafeVerify")
# The upstream lakefile, without Mathlib.
LAKEFILE = """import Lake
open Lake DSL

package SafeVerify

require Cli from git
  "https://github.com/leanprover/lean4-cli.git" @ "{release}"

lean_lib SafeVerify where
  leanOptions := #[⟨`pp.unicode.fun, true⟩, ⟨`autoImplicit, false⟩]

lean_exe safe_verify where
  root := `Main
  supportInterpreter := true
"""
BINARY = Path(".lake", "build", "bin", "safe_verify")
# The checker imports Mathlib twice, about 28 GiB resident on Lean 4.28, and
# its address space is twice that, mostly mapped module files that the
# kernel may evict; its bound is therefore a multiple of a Lean process's.
CHECKER_ADDRESS_FACTOR = 2
# Output of a Lean process stopped by its address-space bound.
OUT_OF_MEMORY = re.compile(r"failed to read file .*\.olean|bad_alloc|out of memory")


def folder(release: str) -> Path:
    if release == DEFAULT_LEAN_RELEASE:
        return STATE_DIR / "safeverify"
    return directory(release) / "safeverify"


def binary(release: str) -> Path:
    return folder(release) / BINARY


def install(release: str) -> Path:
    """Build SafeVerify for `release`; the path of its executable."""
    project = folder(release)
    project.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as clone:
        subprocess.run(["git", "clone", "-q", REPOSITORY, clone], check=True)
        subprocess.run(["git", "-C", clone, "checkout", "-q", COMMIT], check=True)
        for name in SOURCES:
            source, target = Path(clone, name), project / name
            shutil.rmtree(target, ignore_errors=True)
            if source.is_dir():
                shutil.copytree(source, target)
            else:
                shutil.copy(source, target)
    (project / "lakefile.lean").write_text(LAKEFILE.format(release=release))
    (project / "lean-toolchain").write_text(f"leanprover/lean4:{release}\n")
    path = f"{ELAN_HOME / 'bin'}:{os.environ.get('PATH', '')}"
    subprocess.run(["lake", "build", "safe_verify"], cwd=project, check=True,
                   env={**os.environ, "PATH": path})  # fmt: skip
    return binary(release)


class VerifierUnavailable(RuntimeError):
    """A check that ended for lack of memory, which says nothing of the
    submission."""


def verify(
    target: str, submission: str, project: Path, release: str, timeout: int
) -> tuple[bool, str]:
    """Whether `submission` proves the Lean file `target`, with the reason
    when it does not. Both are compiled in the Lake `project` of `release`
    under the sandbox; the caller holds a Lean slot (`limits.LEAN`). The
    checker is built at its first use. A check that runs out of memory is
    repeated once, then raises VerifierUnavailable."""
    if not binary(release).exists():
        install(release)
    for attempt in (1, 2):
        accepted, reason = check(target, submission, project, release, timeout)
        if accepted or not OUT_OF_MEMORY.search(reason):
            return accepted, reason
    raise VerifierUnavailable(reason[-2000:])


def check(
    target: str, submission: str, project: Path, release: str, timeout: int
) -> tuple[bool, str]:
    constructs = executable_constructs(submission)
    if constructs:
        return False, f"constructs that run code: {', '.join(constructs)}"
    work = Path(tempfile.mkdtemp(dir=project, prefix="safeverify_"))
    try:
        for name, text in (("target", target), ("submission", submission)):
            (work / f"{name}.lean").write_text(text)
            ran = communicate(
                sandboxed(["lake", "env", "lean", "-o", f"{work}/{name}.olean",
                           f"{work}/{name}.lean"], project),
                project, timeout, None)  # fmt: skip
            if isinstance(ran, str) or ran[0] != 0:
                reason = ran if isinstance(ran, str) else ran[1]
                return False, f"{name} does not compile:\n{reason}"
        checker = binary(release)
        ran = communicate(
            sandboxed(["lake", "env", str(checker), "--verbose", "--disproofs",
                       f"{work}/target.olean", f"{work}/submission.olean"],
                      project, execute=[checker],
                      memory_mb=CHECKER_ADDRESS_FACTOR * lean_address_megabytes(1.0)),
            project, timeout, None)  # fmt: skip
        if isinstance(ran, str):
            return False, ran
        return ran[0] == 0, ran[1]
    finally:
        shutil.rmtree(work, ignore_errors=True)

if __name__ == "__main__":
    print(install(sys.argv[1]))
