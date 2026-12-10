from pathlib import Path
from aiprover_orchestration.lean.checker import LeanChecker
from aiprover_orchestration.paths import WORKSPACE
r = LeanChecker(WORKSPACE, 1, 600).check_file(Path("experiments/cti/lrec_proof.lean"))
print("ok", r.ok, "sorry warnings", len(r.sorry_warnings), "axioms", r.axioms)
print("\n".join(r.errors[:6])[:3000])
