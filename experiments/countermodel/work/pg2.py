from pathlib import Path
import re
from aiprover_orchestration.lean.checker import LeanChecker
from aiprover_orchestration.paths import WORKSPACE
checker = LeanChecker(WORKSPACE, 1, 300)
for n in (40, 106, 107):
    out = checker.check_file(Path(f"experiments/countermodel/work/L{n}_plausible.lean")).output
    print(n, {k: len(re.findall(k, out)) for k in ["Gave up", "Unable to find", "Found a counter", "uses 'sorry'", "^info"]})
    for m in re.finditer(r".*(Gave up|Unable to find|Found a counter).*", out):
        print("   ", m[0][-220:])
