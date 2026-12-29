import Simes.Primal

namespace Simes

abbrev Profile (K : Nat) := Fin K → Nat
variable {K : Nat}

/-- Unseen has denominator K+1. A crossing decreases one denominator by one. -/
def start : Profile K := fun _ => K+1
def unitBudget : Vec K := fun _ => 1
def advance (d : Profile K) (i : Fin K) : Profile K :=
  fun j => if j = i then d j - 1 else d j
def debit (b : Vec K) (i : Fin K) (w : Q) : Vec K :=
  fun j => if j = i then b j - w else b j
def quote (d : Profile K) (i : Fin K) := price (d i - 1)
def Live (d : Profile K) : Prop :=
  ∀ r, 0 < r → r ≤ K → count (fun i => decide (d i ≤ r)) < r

inductive Rule (K : Nat) where
  | paid
  | row (weights : Fin K → Option Q) (next : Fin K → Rule K)

open Rule

/-- An absent entry spends the entire residual budget on this letter. -/
def spend (w : Fin K → Option Q) (b : Vec K) (i : Fin K) := (w i).getD (b i)

/-- Full labeled semantics. The deficit is the target minus receipts to date. -/
def Valid : Rule K → Profile K → Vec K → Q → Prop
  | paid, _, _, g => g ≤ 0
  | row w next, d, b, g => Live d ∧ ∀ i,
    let z := spend w b i
    0 ≤ z ∧ z ≤ b i ∧ Valid (next i) (advance d i) (debit b i z) (g-quote d i*z)

def liveTest (d : Profile K) : Bool :=
  (List.range K).all fun r => decide (count (fun i => decide (d i ≤ r+1)) < r+1)

theorem liveTest_sound {d : Profile K} (h : liveTest d = true) : Live d := by
  intro r hr hk
  cases r with
  | zero => omega
  | succ r => exact of_decide_eq_true (List.all_eq_true.mp h r (List.mem_range.mpr hk))

/-- Only the first s labels and the next unseen label are tested. -/
def checkAt : Rule K → Nat → Profile K → Vec K → Q → Bool
  | paid, _, _, _, g => decide (g ≤ 0)
  | row w next, s, d, b, g =>
    liveTest d && (List.finRange K).all fun i =>
      if i.val ≤ s then
        let z := spend w b i
        decide (0 ≤ z ∧ z ≤ b i) &&
          checkAt (next i) (max s (i.val+1)) (advance d i) (debit b i z) (g-quote d i*z)
      else true

def checkDual (R : Rule K) (g : Q) := checkAt R 0 start unitBudget g

def canonical (s : Nat) (j : Fin K) : Fin K := ⟨min s j.val, by omega⟩
def exchange (i j a : Fin K) : Fin K :=
  if a = i then j else if a = j then i else a

theorem exchange_twice (i j a : Fin K) : exchange i j (exchange i j a) = a := by
  unfold exchange
  grind

/-- The permutation sends actual names to canonical names. A first appearance
    swaps two unused slots, leaving every earlier name fixed. -/
def renameNext (ρ : Fin K → Fin K) (s : Nat) (i j : Fin K) : Fin K :=
  exchange (ρ i) (canonical s (ρ i)) (ρ j)

def adapt : Rule K → Nat → (Fin K → Fin K) → Rule K
  | paid, _, _ => paid
  | row w next, s, ρ =>
    row (fun i => w (canonical s (ρ i))) fun i =>
      let j := canonical s (ρ i)
      adapt (next j) (max s (j.val+1)) (renameNext ρ s i)

def Injective {α β : Type} (f : α → β) := ∀ i j, f i = f j → i = j

theorem rename_inj {ρ : Fin K → Fin K} (hr : Injective ρ) (s : Nat) (i : Fin K) :
    Injective (renameNext ρ s i) := by
  intro a b e
  apply hr
  have e := congrArg (exchange (ρ i) (canonical s (ρ i))) e
  simpa [renameNext, exchange_twice] using e

theorem unchanged {α : Type} {v : Fin K → α} {a : α} {s : Nat}
    (h : ∀ i, s ≤ i.val → v i = a) (i j : Fin K) :
    v (exchange i (canonical s i) j) = v j := by
  by_cases e : i.val ≤ s
  · have c : canonical s i = i := Fin.ext (Nat.min_eq_right e)
    rw [c]
    unfold exchange
    grind
  have hi := h i (by omega)
  have hc := h (canonical s i) (by simp [canonical]; omega)
  unfold exchange
  grind

theorem rename_self (ρ : Fin K → Fin K) (s : Nat) (i : Fin K) :
    renameNext ρ s i i = canonical s (ρ i) := by simp [renameNext, exchange]

theorem adapt_sound {R : Rule K} {s : Nat} {d : Profile K} {b : Vec K} {g : Q}
    (h : checkAt R s d b g = true)
    (unseen : ∀ j, s ≤ j.val → d j = K+1 ∧ b j = 1)
    {ρ : Fin K → Fin K} (hr : Injective ρ) :
    Valid (adapt R s ρ) (d ∘ ρ) (b ∘ ρ) g := by
  induction R generalizing s d b g ρ with
  | paid => exact of_decide_eq_true (p := g ≤ 0) h
  | row w next ih =>
    simp only [checkAt, Bool.and_eq_true, List.all_eq_true] at h
    refine ⟨?_, ?_⟩
    · intro r hp hk
      exact Nat.lt_of_le_of_lt (count_embed ρ hr (fun _ e => e)) (liveTest_sound h.1 r hp hk)
    intro i
    let j := canonical s (ρ i)
    let σ := renameNext ρ s i
    have hs : j.val ≤ s := Nat.min_le_left _ _
    have hv := h.2 j (List.mem_finRange j)
    simp only [ite_eq_left hs, Bool.and_eq_true, decide_eq_true_eq] at hv
    have md (l) : d (σ l) = d (ρ l) := unchanged (fun a ha => (unseen a ha).1) _ _
    have mb (l) : b (σ l) = b (ρ l) := unchanged (fun a ha => (unseen a ha).2) _ _
    have hi : σ i = j := rename_self _ _ _
    have fj : b (ρ i) = b j := (mb i).symm.trans (congrArg b hi)
    have fd : d (ρ i) = d j := (md i).symm.trans (congrArg d hi)
    have same : spend (fun l => w (canonical s (ρ l))) (b ∘ ρ) i = spend w b j := by
      simp [spend, fj, j]
    let z := spend w b j
    have hn : Injective σ := rename_inj hr _ _
    have eq (l) : σ l = j ↔ l = i :=
      ⟨fun e => hn _ _ (e.trans hi.symm), fun e => e.symm ▸ hi⟩
    have da : advance (d ∘ ρ) i = (advance d j) ∘ σ := by
      funext l
      simp [advance, eq, md]
    have ba : debit (b ∘ ρ) i z = (debit b j z) ∘ σ := by
      funext l
      simp [debit, eq, mb]
    have qa : quote (d ∘ ρ) i = quote d j := by simp [quote, fd]
    have hu : ∀ a, max s (j.val+1) ≤ a.val →
        advance d j a = K+1 ∧ debit b j z a = 1 := by
      intro a ha
      have ne : a ≠ j := by omega
      simp [advance, debit, ne, unseen a (by omega)]
    dsimp only
    rw [same, da, ba, qa, Function.comp_apply, fj]
    exact ⟨hv.1.1,hv.1.2,ih j hv.2 hu hn⟩

theorem checkDual_sound {R : Rule K} {g : Q} (h : checkDual R g = true) :
    Valid (adapt R 0 id) start unitBudget g :=
  adapt_sound h (fun _ _ => ⟨rfl,rfl⟩) (ρ := id) (fun _ _ e => e)

/-- First-entry words include exactly the triggering letter. -/
inductive FirstEntry : Profile K → List (Fin K) → Prop where
  | hit {d} : ¬ Live d → FirstEntry d []
  | more {d i l} : Live d → FirstEntry (advance d i) l → FirstEntry d (i::l)

def receipts : Rule K → Profile K → Vec K → List (Fin K) → Q × Vec K
  | paid, _, b, _ => (0,b)
  | row _ _, _, b, [] => (0,b)
  | row w next, d, b, i::l =>
    let z := spend w b i
    let a := receipts (next i) (advance d i) (debit b i z) l
    (quote d i*z + a.1, a.2)

theorem debit_bounds {b : Vec K} (hb : ∀ j, 0 ≤ b j) (i : Fin K)
    {z : Q} (hz : 0 ≤ z) (he : z ≤ b i) (j : Fin K) :
    0 ≤ debit b i z j ∧ debit b i z j ≤ b j := by
  have := hb j
  unfold debit
  grind

theorem word_guarantee {R : Rule K} {d : Profile K} {b : Vec K} {g : Q} {l : List (Fin K)}
    (h : Valid R d b g) (hb : ∀ i, 0 ≤ b i) (hw : FirstEntry d l) :
    g ≤ (receipts R d b l).1 ∧
    ∀ i, 0 ≤ (receipts R d b l).2 i ∧ (receipts R d b l).2 i ≤ b i := by
  induction R generalizing d b g l with
  | paid => exact ⟨h,fun i => ⟨hb i,Rat.le_refl⟩⟩
  | row w next ih =>
    cases hw with
    | hit hn => exact False.elim (hn h.1)
    | @more _ i l _ he =>
      obtain ⟨hz,hz',hy⟩ := h.2 i
      have bound := debit_bounds hb i hz hz'
      have a := ih i hy (fun j => (bound j).1) he
      rw [receipts]
      exact ⟨Rat.le_add_iff_sub_le.mpr (by have := a.1; grind_linarith),
        fun j => ⟨(a.2 j).1,Rat.le_trans (a.2 j).2 (bound j).2⟩⟩

end Simes
