from pathlib import Path
import re
from aiprover_orchestration.lean.checker import LeanChecker
from aiprover_orchestration.paths import WORKSPACE
names = ["Primrec.int_add","Primrec.int_mul","Filter.Ultrafilter.eventually_not","Filter.Germ.LiftPred.mono","Subring.natCast_mem","AddValuation.map_eq_top",
 "Primrec.list_replicate","Computable.list_map","Computable.list_flatMap","Primrec.nat_gcd","Nat.Primrec.gcd","Computable.of_prim","Primrec.to_comp","Finset.prod_univ_option",
 "List.bind","List.sum_bind","List.indexOf","List.sum_flatMap","Primrec.list_map","Primrec.list_flatMap","Filter.Germ.coe_eq","Filter.Germ.liftRel_coe","Filter.Germ.liftPred_coe","Filter.Germ.map_coe","Filter.Germ.inductionOn₂","hensels_lemma"]
src = "import Mathlib\n" + "".join(f"#check @{n}\n" for n in names)
Path("experiments/clause_absence.lean").write_text(src)
r = LeanChecker(WORKSPACE, 1, 600).check_file(Path("experiments/clause_absence.lean"))
bad = {names[int(m[1]) - 2] for e in r.errors for m in [re.search(r"clause_absence\.lean:(\d+):", e)] if m}
dep = {names[int(m[1]) - 2] for e in r.output.split("\n") for m in [re.search(r"clause_absence\.lean:(\d+):\d+: warning: .*deprecated", e)] if m}
for n in names: print(("MISSING   " if n in bad else "exists    ") + n + ("  (deprecated alias)" if n in dep else ""))
