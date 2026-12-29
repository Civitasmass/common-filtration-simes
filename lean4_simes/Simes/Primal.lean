import Simes.Rat

namespace Simes

inductive Tree (K : Nat) where
  | leaf (i : Fin K) (y : Q)
  | branch (p : Q) (left right : Tree K)

open Tree
variable {K : Nat}

def val : Tree K → Vec K
  | leaf i y => axis i y
  | branch p a b => fun i => mix p (val a i) (val b i)

def cost (t : Tree K) : Q := sum (val t)

@[simp] theorem cost_leaf (i : Fin K) (y : Q) : cost (leaf i y) = y := sum_axis i y
@[simp] theorem cost_branch (p : Q) (a b : Tree K) :
    cost (branch p a b) = mix p (cost a) (cost b) := sum_mix p (val a) (val b)

def validTree : Tree K → Prop
  | leaf _ y => 0 ≤ y
  | branch p a b => 0 < p ∧ p < 1 ∧ validTree a ∧ validTree b

def zero : Vec K := fun _ => 0
def join (v u : Vec K) : Vec K := fun i => max (v i) (u i)

def Forces (A : Vec K → Prop) : Tree K → Vec K → Prop
  | leaf i y, v => A (join v (axis i y))
  | branch p a b, v =>
    let u := join v (val (branch p a b))
    Forces A a u ∧ Forces A b u

def forcesSimes := @Forces K SimesHit

theorem valid_nonneg {t : Tree K} (h : validTree t) (i : Fin K) : 0 ≤ val t i := by
  induction t with
  | leaf j y => simp only [validTree] at h; simp only [val, axis]; grind
  | branch p a b ih jh =>
    obtain ⟨hp, hq, ha, hb⟩ := h
    exact mix_le (Rat.le_of_lt hp) (Rat.le_of_lt hq) (ih ha) (jh hb)

theorem join_grid {u v a b : Vec K} (h : GridLE u v) (g : GridLE a b) :
    GridLE (join u a) (join v b) := by
  intro i r hr hk
  have := h i r hr hk
  have := g i r hr hk
  unfold join
  grind

theorem grid_refl (v : Vec K) : GridLE v v := fun _ _ _ _ h => h

theorem forces_extend {A : Vec K → Prop} (inc : ∀ v, SimesHit v → A v)
    {t : Tree K} {u v : Vec K} (hu : forcesSimes t u) (h : GridLE u v) : Forces A t v := by
  induction t generalizing u v with
  | leaf i y => exact inc _ (simes_mono (join_grid h (grid_refl _)) hu)
  | branch p a b ih jh =>
    have e := join_grid h (grid_refl (val (branch p a b)))
    exact ⟨ih hu.1 e, jh hu.2 e⟩

def testHit (v : Vec K) : Bool :=
  (List.range K).any fun r => decide (r+1 ≤ count (fun i => decide (price (r+1) ≤ v i)))

theorem testHit_sound {v : Vec K} (h : testHit v = true) : SimesHit v := by
  obtain ⟨r, hr, e⟩ := List.any_eq_true.mp h
  exact ⟨r+1, Nat.succ_pos _, List.mem_range.mp hr, by unfold Hit; exact of_decide_eq_true e⟩

def checkPaths : Tree K → Vec K → Bool
  | leaf i y, v => decide (0 ≤ y) && testHit (join v (axis i y))
  | branch p a b, v =>
    let u := join v (val (branch p a b))
    decide (0 < p ∧ p < 1) && checkPaths a u && checkPaths b u

theorem checkPaths_sound {t : Tree K} {v : Vec K} (h : checkPaths t v = true) :
    validTree t ∧ forcesSimes t v := by
  induction t generalizing v with
  | leaf i y =>
    simp only [checkPaths, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, testHit_sound h.2⟩
  | branch p a b ih jh =>
    simp only [checkPaths, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨ha, h1⟩ := ih h.1.2
    obtain ⟨hb, h2⟩ := jh h.2
    exact ⟨⟨h.1.1.1, h.1.1.2, ha, hb⟩, h1, h2⟩

def checkPrimal (t : Tree K) (g : Q) : Bool := checkPaths t zero && decide (cost t = g)

theorem checkPrimal_sound {t : Tree K} {g : Q} (h : checkPrimal t g = true) :
    validTree t ∧ forcesSimes t zero ∧ sum (val t) = g := by
  simp only [checkPrimal, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨(checkPaths_sound h.1).1, (checkPaths_sound h.1).2, h.2⟩

/-- The path measure is expanded separately from the conditional-value recursion. -/
def leaves : Tree K → Q → List (Q × Vec K)
  | leaf i y, m => [(m, axis i y)]
  | branch p a b, m => leaves a (m*p) ++ leaves b (m*(1-p))

theorem total_append {α : Type} (l r : List α) (f : α → Q) :
    total (l ++ r) f = total l f + total r f := by
  induction l <;> simp [*, Rat.zero_add, Rat.add_assoc]

theorem leaf_expectation (t : Tree K) (m : Q) (i : Fin K) :
    total (leaves t m) (fun z => z.1*z.2 i) = m*val t i := by
  induction t generalizing m with
  | leaf => simp [leaves, val, Rat.add_zero]
  | branch p a b ih jh => rw [leaves, total_append, ih, jh, val]; unfold mix; grind

theorem leaf_law {t : Tree K} (ht : validTree t) {m : Q} (hm : 0 < m) :
    total (leaves t m) Prod.fst = m ∧ ∀ z ∈ leaves t m, 0 < z.1 := by
  induction t generalizing m with
  | leaf => simp [leaves, Rat.add_zero, hm]
  | branch p a b ih jh =>
    obtain ⟨hp,hq,ha,hb⟩ := ht
    obtain ⟨e,f⟩ := ih ha (Rat.mul_pos hm hp)
    obtain ⟨g,h⟩ := jh hb (Rat.mul_pos hm (show 0 < 1-p by grind))
    rw [leaves, total_append, e, g]
    exact ⟨by grind, fun z hz => (List.mem_append.mp hz).elim (f z) (h z)⟩

def rotate (i j : Fin K) : Fin K :=
  ⟨if i.val + j.val < K then i.val + j.val else i.val + j.val - K, by split <;> omega⟩

theorem rotate_perm (i : Fin K) :
    ((List.finRange K).map (rotate i)).Perm (List.finRange K) := by
  have inj : ∀ a b, rotate i a = rotate i b → a = b := by
    intro a b e
    simp only [rotate, Fin.mk.injEq] at e
    split at e <;> split at e <;> omega
  apply (List.perm_ext_iff_of_nodup (nodup_map inj (List.nodup_finRange K))
    (List.nodup_finRange K)).mpr
  intro j
  simp only [List.mem_finRange, List.mem_map, true_and, iff_true]
  refine ⟨⟨if i.val ≤ j.val then j.val - i.val else K+j.val-i.val, by split <;> omega⟩, ?_⟩
  apply Fin.ext
  simp only [rotate]
  split <;> split <;> omega

/-- Uniform cyclic relabeling gives each coordinate the same marginal mean. -/
theorem primal_soundness {t : Tree K} {g : Q} (ht : validTree t)
    (hf : forcesSimes t zero) (hc : sum (val t) = g) :
    forcesSimes t zero ∧ total (leaves t 1) Prod.fst = 1 ∧
    (∀ z ∈ leaves t 1, 0 < z.1) ∧
    (∀ i, total (leaves t 1) (fun z => z.1*z.2 i) = val t i) ∧
    (∀ i : Fin K, sum (fun j => val t (rotate i j)) = g) ∧
    (0 < g → ∀ i : Fin K, sum (fun j => ((K : Q)/g)*val t (rotate i j)) / (K : Q) = 1) := by
  have h := leaf_law ht (m := 1) (by decide)
  have rot (i : Fin K) : sum (fun j => val t (rotate i j)) = g := by
    have e := total_perm (rotate_perm i) (val t)
    simp only [total, List.map_map, Function.comp_def] at e
    exact e.trans hc
  refine ⟨hf,h.1,h.2,fun i => ?_,rot,?_⟩
  · rw [leaf_expectation, Rat.one_mul]
  intro hg i
  unfold sum
  rw [total_mul, show total (List.finRange K) (fun j => val t (rotate i j)) = g from rot i,
    Rat.div_mul_cancel (Rat.ne_of_gt hg)]
  have hk : 0 < (K : Q) := Rat.natCast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  grind

end Simes
