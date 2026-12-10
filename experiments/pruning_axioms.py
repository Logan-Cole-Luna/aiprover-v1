import glob, re
from pathlib import Path
from aiprover_orchestration.lean.checker import LeanChecker
from aiprover_orchestration.paths import WORKSPACE
ck = LeanChecker(WORKSPACE, 2, 600)
for f in sorted(glob.glob("experiments/pruning_files/e*/*.lean")):
    t = Path(f).read_text()
    names = re.findall(r"(?m)^(?:theorem|lemma)\s+([\w.']+)", t)
    # the file's own namespace, if any
    ns = re.findall(r"(?m)^namespace\s+(\S+)", t)
    prefix = ".".join(ns[:1]) + "." if ns else ""
    out = Path(f).with_name("axioms_" + Path(f).name)
    out.write_text(t.rstrip() + "\n" + "".join(f"#print axioms {prefix}{n}\n" for n in names))
    r = ck.check_file(out)
    ax = set(re.findall(r"\b(sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler|propext|Classical\.choice|Quot\.sound)\b", r.output))
    print(Path(f).parent.name, Path(f).name, len(names), "theorems; axioms:", sorted(ax), "ok" if r.ok else r.errors[:1])
