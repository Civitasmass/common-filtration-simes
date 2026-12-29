import Simes.BranchAdmissibility

namespace Simes
variable {K n : Nat}

def Optimal (t : Tree K) := validTree t ∧ forcesSimes t zero ∧
  ∀ u : Tree K, validTree u → forcesSimes u zero → cost t ≤ cost u

/-- Both extrema of the finite game, with a distinguished branch. -/
structure Exact (t : Tree (n+1)) (R : Rule (n+1)) (g κ π : Q) : Prop where
  primal : Optimal t
  value : cost t = g
  dual : Valid R start unitBudget g
  upper : ∀ S : Rule (n+1), ∀ a, Valid S start unitBudget a → a ≤ g
  positive : 0 < g
  correction : 1/g = κ
  spine : Nonempty (HasSpine t π)

theorem exact_of_valid {t : Tree (n+1)} {R : Rule (n+1)} {g κ π : Q}
    (hp : checkPrimal t g = true) (h : Valid R start unitBudget g)
    (hs : HasSpine t π) (hg : 0 < g) (hk : 1/g = κ) : Exact t R g κ π := by
  obtain ⟨ht,hf,hc⟩ := checkPrimal_sound hp
  change cost t = g at hc
  exact ⟨⟨ht,hf,fun _ ha hb => hc.symm ▸ weak_duality_finite ha hb h⟩,
    hc,h,fun _ _ hr => Rat.le_trans (weak_duality_finite ht hf hr) (by change cost t ≤ g; rw [hc]; exact Rat.le_refl),hg,hk,⟨hs⟩⟩

theorem exact_of_checks {t : Tree (n+1)} {R : Rule (n+1)} {g κ π : Q}
    (hp : checkPrimal t g = true) (hd : checkDual R g = true)
    (hs : HasSpine t π) (hg : 0 < g) (hk : 1/g = κ) :
    Exact t (adapt R 0 id) g κ π :=
  exact_of_valid hp (checkDual_sound hd) hs hg hk

def StrictEnlargement (K : Nat) (g : Q) :=
  ∀ x : Vec K, Corner x → ∃ u : Tree K, validTree u ∧ Forces (Enlarged x) u zero ∧ cost u < g

theorem Exact.admissible {t : Tree (n+1)} {R : Rule (n+1)} {g κ π : Q}
    (e : Exact t R g κ π) : StrictEnlargement (n+1) g := by
  intro x hx
  obtain ⟨s⟩ := e.spine
  obtain ⟨ht,hf,_,_,_,hc⟩ :=
    branch_perturbation_theorem e.primal.1 e.primal.2.1 s hx
  exact ⟨splice s x,ht,hf,e.value ▸ hc⟩

end Simes
