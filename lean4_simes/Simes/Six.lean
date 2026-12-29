import Simes.SixPrimal
import Simes.SixData

namespace Simes

theorem K6.dual : ∃ R : Rule 6, Valid R start unitBudget K6.g := by
  have h : Compression.Funds K6.certificate.val id unitBudget K6.g := by
    intro j
    have d : K6.certificate.val.B (id j) = 73277119707822000 := by
      change Compression.six _ _ _ _ _ _ j = _
      unfold Compression.six
      split <;> rfl
    rw [d]
    change K6.g * ((73277119707822000 : Nat) : Q) ≤ 1 * ((41811696974956223 : Nat) : Q)
    decide +kernel
  have e : K6.certificate.val.d ∘ id = start := by
    funext j
    change Compression.six _ _ _ _ _ _ j = 7
    unfold Compression.six
    split <;> rfl
  rw [← e]
  exact K6.certificate.property.2 id unitBudget K6.g (fun _ _ h => h)
    (fun _ => show (0 : Q) ≤ 1 by decide) (by decide +kernel) h

theorem kappa6_exact : ∃ R, Exact K6.tree R (41811696974956223/73277119707822000)
    (73277119707822000/41811696974956223) (129631/13410335268) := by
  obtain ⟨R,h⟩ := K6.dual
  exact ⟨R,exact_of_valid K6.primal h K6.spine (by decide +kernel) (by decide +kernel)⟩

theorem simes_admissible_K6 : StrictEnlargement 6 (41811696974956223/73277119707822000) := by
  obtain ⟨_,e⟩ := kappa6_exact
  exact e.admissible

end Simes
