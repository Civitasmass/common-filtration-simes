import Simes.Dual

namespace Simes
variable {K : Nat}

def Canonical : Nat → List (Fin K) → Prop
  | _, [] => True
  | s, i::l => i.val ≤ s ∧ Canonical (max s (i.val+1)) l

theorem perm_of_inj {ρ : Fin K → Fin K} (h : Injective ρ) :
    ((List.finRange K).map ρ).Perm (List.finRange K) := by
  have n := nodup_map h (List.nodup_finRange K)
  apply (List.perm_ext_iff_of_nodup n (List.nodup_finRange K)).mpr
  intro i
  refine ⟨fun _ => List.mem_finRange _,fun _ => ?_⟩
  apply Classical.byContradiction
  intro missing
  have e := (List.nodup_cons.mpr ⟨missing,n⟩).length_le_of_subset
    (l₂ := List.finRange K) (fun _ _ => List.mem_finRange _)
  simp at e
  omega

theorem live_equivariant {ρ : Fin K → Fin K} (h : Injective ρ) (d : Profile K) :
    Live (d ∘ ρ) ↔ Live d := by
  have e (r) := (perm_of_inj h).countP_eq (fun i => decide (d i ≤ r))
  simp only [List.countP_map,Function.comp_def] at e
  simp only [Live,count,Function.comp_apply,e]

theorem entry_equivariant {ρ : Fin K → Fin K} (h : Injective ρ) {l : List (Fin K)}
    {d : Profile K} (e : FirstEntry (d ∘ ρ) l) : FirstEntry d (l.map ρ) := by
  induction l generalizing d with
  | nil =>
    cases e with
    | hit a => exact .hit (fun u => a ((live_equivariant h _).mpr u))
  | cons i l ih =>
    have a : advance (d ∘ ρ) i = (advance d (ρ i)) ∘ ρ := by
      funext j
      simp [advance,show ρ j = ρ i ↔ j = i from ⟨h _ _,congrArg ρ⟩]
    cases e with
    | more live tail =>
      rw [a] at tail
      exact .more ((live_equivariant h _).mp live) (ih tail)

theorem rename_word (s : Nat) (l : List (Fin K)) {ρ : Fin K → Fin K} (h : Injective ρ) :
    ∃ σ : Fin K → Fin K, Injective σ ∧ Canonical s (l.map σ) ∧
      ∀ a, (ρ a).val < s → σ a = ρ a := by
  induction l generalizing ρ s with
  | nil => exact ⟨ρ,h, trivial,fun _ _ => rfl⟩
  | cons i l ih =>
    let j := canonical s (ρ i)
    let τ := renameNext ρ s i
    have e : τ i = j := rename_self _ _ _
    obtain ⟨σ,hi,hc,hf⟩ := ih (ρ := τ) (max s (j.val+1)) (rename_inj h s i)
    have hj : σ i = j := (hf i (by rw [e]; omega)).trans e
    refine ⟨σ,hi,?_,?_⟩
    · rw [List.map_cons,hj]
      exact ⟨Nat.min_le_left _ _,hc⟩
    intro a ha
    have eq : τ a = ρ a := by
      by_cases b : (ρ i).val ≤ s
      · have c : canonical s (ρ i) = ρ i := Fin.ext (Nat.min_eq_right b)
        unfold τ renameNext exchange
        rw [c]
        grind
      have b1 : ρ a ≠ ρ i := by omega
      have b2 : ρ a ≠ canonical s (ρ i) := by
        intro ew
        have := congrArg Fin.val ew
        simp only [canonical] at this
        omega
      simp [τ,renameNext,exchange,b1,b2]
    exact (hf a (by rw [eq]; omega)).trans eq

theorem canonical_coverage {l : List (Fin K)} (e : FirstEntry start l) :
    ∃ σ : Fin K → Fin K, ((List.finRange K).map σ).Perm (List.finRange K) ∧
      Canonical 0 (l.map σ) ∧ FirstEntry start (l.map σ) := by
  obtain ⟨σ,h,a,_⟩ := rename_word 0 l (ρ := id) (fun _ _ e => e)
  exact ⟨σ,perm_of_inj h,a,entry_equivariant h e⟩

theorem canonical_receipts {l : List (Fin K)} {s : Nat} (h : Canonical s l)
    (R : Rule K) (d : Profile K) (b : Vec K) :
    receipts (adapt R s id) d b l = receipts R d b l := by
  induction l generalizing R s d b with
  | nil => cases R <;> rfl
  | cons i l ih =>
    cases R with
    | paid => rfl
    | row w next =>
      have a : canonical s (id i) = i := Fin.ext (Nat.min_eq_right h.1)
      have f : renameNext id s i = id := by
        funext j
        unfold renameNext exchange
        rw [a]
        simp; grind
      simp only [adapt,receipts,spend,a,f,ih h.2]

theorem canonical_guarantee {l : List (Fin K)} {R : Rule K} {g : Q}
    (ok : checkDual R g = true) (h : Canonical 0 l) (e : FirstEntry start l) :
    g ≤ (receipts R start unitBudget l).1 ∧
    ∀ i, 0 ≤ (receipts R start unitBudget l).2 i ∧ (receipts R start unitBudget l).2 i ≤ 1 := by
  rw [← canonical_receipts h R]
  exact word_guarantee (checkDual_sound ok) (fun _ => show (0 : Q) ≤ 1 by decide) e

end Simes
