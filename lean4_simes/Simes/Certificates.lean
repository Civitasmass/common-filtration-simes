import Simes.Exact
import Simes.Data2
import Simes.Data3
import Simes.Data4
import Simes.Data5

namespace Simes
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

open K2 in
def spine2 : HasSpine tree (1/2) :=
  ⟨.mark 0 .tip, rfl, by decide +kernel, rfl, by decide +kernel⟩

open K3 in
def spine3 : HasSpine tree (1/9) :=
  ⟨.left (2/3) (.mark 0 (.mark 1 .tip)) t7, rfl, by decide +kernel, rfl, by decide +kernel⟩

open K4 in
def spine4 : HasSpine tree (9/800) :=
  ⟨.left (3/5) (.left (3/5) (.mark 0 (.left (3/4) (.mark 1 (.mark 2 .tip)) t8)) t19) t30,
   rfl, by decide +kernel, rfl, by decide +kernel⟩

open K5 in
def spine5 : HasSpine tree (2612271/5286260000) :=
  ⟨.left (391/1238) (.left (17/25) (.left (262/427) (.mark 0 (.left (3/4)
    (.left (3/4) (.mark 1 (.left (4/5) (.mark 2 (.mark 3 .tip)) t9)) t19) t24)) t47) t73) t87,
   rfl, by decide +kernel, rfl, by decide +kernel⟩

theorem kappa2_exact : Exact K2.tree (adapt K2.rule 0 id) (3/4) (4/3) (1/2) :=
  exact_of_checks (by decide +kernel) (by decide +kernel) spine2 (by decide +kernel) (by decide +kernel)

theorem kappa3_exact : Exact K3.tree (adapt K3.rule 0 id) (2/3) (3/2) (1/9) :=
  exact_of_checks (by decide +kernel) (by decide +kernel) spine3 (by decide +kernel) (by decide +kernel)

theorem kappa4_exact : Exact K4.tree (adapt K4.rule 0 id) (1193/1920) (1920/1193) (9/800) :=
  exact_of_checks (by decide +kernel) (by decide +kernel) spine4 (by decide +kernel) (by decide +kernel)

theorem kappa5_exact : Exact K5.tree (adapt K5.rule 0 id) (46996167149/79293900000)
    (79293900000/46996167149) (2612271/5286260000) :=
  exact_of_checks (by decide +kernel) (by decide +kernel) spine5 (by decide +kernel) (by decide +kernel)

theorem simes_admissible_K2 : StrictEnlargement 2 (3/4) := kappa2_exact.admissible
theorem simes_admissible_K3 : StrictEnlargement 3 (2/3) := kappa3_exact.admissible
theorem simes_admissible_K4 : StrictEnlargement 4 (1193/1920) := kappa4_exact.admissible
theorem simes_admissible_K5 : StrictEnlargement 5 (46996167149/79293900000) :=
  kappa5_exact.admissible

end Simes
