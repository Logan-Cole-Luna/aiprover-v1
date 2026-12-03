import sys
from pathlib import Path
from aiprover_orchestration.lean.checker import LeanChecker
from aiprover_orchestration.paths import WORKSPACE
print(LeanChecker(WORKSPACE, 1, 300).check_file(Path(sys.argv[1])).output[:2500])
