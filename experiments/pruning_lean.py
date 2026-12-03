import glob
from pathlib import Path
from aiprover_orchestration.lean.checker import LeanChecker
from aiprover_orchestration.paths import WORKSPACE
ck = LeanChecker(WORKSPACE, 3, 600)
for f in sorted(glob.glob("experiments/pruning_files/e*/*.lean")):
    r = ck.check_file(Path(f))
    print(f.split("pruning_files/")[1], "ok" if r.ok else "ERRORS", "sorry" if r.sorry_warnings else "", (r.errors[0][:160].replace("\n"," ") if r.errors else ""), flush=True)
