import Simes.Certificates
import Simes.Six
import Simes.Admissibility
import Simes.Dimension
import Simes.EntropyCore
import Simes.MonotonePF
import Simes.SupFDR

namespace Simes
open Merger

theorem corrected_simes :
    Sharp 2 (3/4) ∧ Sharp 3 (2/3) ∧ Sharp 4 (1193/1920) ∧
    Sharp 5 (46996167149/79293900000) ∧ Sharp 6 (41811696974956223/73277119707822000) := by
  obtain ⟨_,e⟩ := kappa6_exact
  exact ⟨sharp_of_exact kappa2_exact (by decide +kernel),
    sharp_of_exact kappa3_exact (by decide +kernel),
    sharp_of_exact kappa4_exact (by decide +kernel),
    sharp_of_exact kappa5_exact (by decide +kernel),
    sharp_of_exact e (by decide +kernel)⟩

end Simes
