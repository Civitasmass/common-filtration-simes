import Std

namespace Simes

abbrev Q := Rat
abbrev Vec (K : Nat) := Fin K → Q

def price (r : Nat) : Q := 1 / (r : Q)

theorem price_pos {r : Nat} (hr : 0 < r) : 0 < price r := by
  apply (Rat.lt_div_iff (Rat.natCast_pos.mpr hr)).2
  simp
  decide

theorem price_anti {s r : Nat} (hs : 0 < s) (h : s ≤ r) : price r ≤ price s := by
  apply Rat.not_lt.mp
  intro e
  have h1 := (Rat.div_lt_iff (Rat.natCast_pos.mpr hs)).1 e
  have h2 := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr h)
    (Rat.le_of_lt (price_pos (Nat.lt_of_lt_of_le hs h)))
  have h3 : price r * (r : Q) = 1 :=
    Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr (by omega)))
  grind

theorem price_iff {r : Nat} (hr : 0 < r) {x : Q} :
    price r ≤ x ↔ 1 ≤ (r : Q) * x := by
  rw [← Rat.not_lt, ← Rat.not_lt (a := (r : Q) * x), price,
    Rat.lt_div_iff' (Rat.natCast_pos.mpr hr)]

def mix (p a b : Q) := p*a + (1-p)*b

theorem mix_le {p a b c : Q} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ha : c ≤ a) (hb : c ≤ b) : c ≤ mix p a b := by
  have h := Rat.mul_le_mul_of_nonneg_left ha hp
  have k := Rat.mul_le_mul_of_nonneg_left hb (show 0 ≤ 1-p by grind)
  unfold mix
  grind

variable {α : Type} {K : Nat}

def total (l : List α) (f : α → Q) : Q := (l.map f).sum
def sum (v : Vec K) := total (List.finRange K) v

@[simp] theorem total_nil (f : α → Q) : total [] f = 0 := rfl
@[simp] theorem total_cons (x : α) (l : List α) (f : α → Q) :
    total (x::l) f = f x + total l f := by simp [total]

theorem total_perm {l r : List α} (p : l.Perm r) (f : α → Q) :
    total l f = total r f := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [total_cons]; grind
  | trans _ _ a b => exact a.trans b

theorem total_congr {l : List α} {f g : α → Q}
    (h : ∀ i ∈ l, f i = g i) : total l f = total l g :=
  congrArg List.sum (List.map_congr_left h)

theorem total_mono {l : List α} {f g : α → Q}
    (h : ∀ i ∈ l, f i ≤ g i) : total l f ≤ total l g := by
  induction l with
  | nil => exact Rat.le_refl
  | cons i l ih =>
    have a := h i (by simp)
    have b := ih fun j hj => h j (by simp [hj])
    simp only [total_cons]
    grind

theorem total_add (l : List α) (f g : α → Q) :
    total l (fun i => f i + g i) = total l f + total l g := by
  induction l <;> simp only [total_nil, total_cons] <;> grind

theorem total_sub (l : List α) (f g : α → Q) :
    total l (fun i => f i - g i) = total l f - total l g := by
  induction l <;> simp only [total_nil, total_cons] <;> grind

theorem total_mul (l : List α) (p : Q) (f : α → Q) :
    total l (fun i => p * f i) = p * total l f := by
  induction l <;> simp only [total_nil, total_cons] <;> grind

@[simp] theorem total_zero (l : List α) : total l (fun _ => 0) = 0 := by
  induction l <;> simp [*, Rat.zero_add]

theorem total_nonneg {l : List α} {f : α → Q} (h : ∀ i ∈ l, 0 ≤ f i) :
    0 ≤ total l f := by
  rw [← total_zero l]
  exact total_mono h

theorem total_swap {β : Type} (l : List α) (r : List β) (f : α → β → Q) :
    total l (fun i => total r (f i)) = total r (fun j => total l (fun i => f i j)) := by
  induction l <;> simp [*, total_add]

theorem sum_change (f g : Vec K) (i : Fin K) (h : ∀ j, j ≠ i → f j = g j) :
    sum f = sum g + (f i - g i) := by
  have e := List.perm_cons_erase (List.mem_finRange i)
  have a : total ((List.finRange K).erase i) f = total ((List.finRange K).erase i) g :=
    total_congr fun j hj => h j (((List.nodup_finRange K).mem_erase_iff.mp hj).1)
  unfold sum
  rw [total_perm e f, total_perm e g, total_cons, total_cons, a]
  grind

def axis (i : Fin K) (y : Q) : Vec K := fun j => if j = i then y else 0

@[simp] theorem sum_axis (i : Fin K) (y : Q) : sum (axis i y) = y := by
  rw [sum_change _ (fun _ => 0) i (by intro j hj; simp [axis, hj])]
  simp [axis, sum, Rat.add_zero, Rat.zero_add, Rat.sub_eq_add_neg]

theorem sum_mix (p : Q) (u v : Vec K) :
    sum (fun i => mix p (u i) (v i)) = mix p (sum u) (sum v) := by
  simp only [sum, mix, total_add, total_mul]

/-- Count a predicate over all labels. -/
def count (p : Fin K → Bool) := (List.finRange K).countP p

theorem nodup_map {β : Type} {f : α → β} {l : List α}
    (hf : ∀ i j, f i = f j → i = j) (hl : l.Nodup) : (l.map f).Nodup :=
  List.pairwise_map.mpr (hl.imp fun h e => h (hf _ _ e))

theorem count_embed {N : Nat} {p : Fin K → Bool} {q : Fin N → Bool}
    (f : Fin K → Fin N) (inj : ∀ i j, f i = f j → i = j)
    (h : ∀ i, p i → q (f i)) : count p ≤ count q := by
  unfold count
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter,
    ← List.length_map (f := f)]
  apply List.Nodup.length_le_of_subset
    (nodup_map inj ((List.nodup_finRange K).sublist List.filter_sublist))
  intro j hj
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
  exact List.mem_filter.mpr ⟨List.mem_finRange _, h i (List.mem_filter.mp hi).2⟩

theorem count_mono {p q : Fin K → Bool} (h : ∀ i, p i → q i) : count p ≤ count q :=
  count_embed id (fun _ _ e => e) h

def Hit (v : Vec K) (r : Nat) := r ≤ count (fun i => decide (price r ≤ v i))
def SimesHit (v : Vec K) := ∃ r, 0 < r ∧ r ≤ K ∧ Hit v r
def GridLE (v u : Vec K) :=
  ∀ i r, 0 < r → r ≤ K → price r ≤ v i → price r ≤ u i

theorem hit_mono {v u : Vec K} (h : GridLE v u) {r : Nat} (hr : 0 < r)
    (hk : r ≤ K) (a : Hit v r) : Hit u r :=
  Nat.le_trans a (count_mono fun i e => decide_eq_true (h i r hr hk (of_decide_eq_true e)))

theorem simes_mono {v u : Vec K} (h : GridLE v u) (a : SimesHit v) : SimesHit u := by
  obtain ⟨r, hr, hk, e⟩ := a
  exact ⟨r, hr, hk, hit_mono h hr hk e⟩

theorem hit_all {v : Vec K} : Hit v K ↔ ∀ i, price K ≤ v i := by
  have a := @List.countP_le_length _ (fun i => decide (price K ≤ v i)) (List.finRange K)
  rw [List.length_finRange] at a
  unfold Hit count
  have eq := @List.countP_eq_length _ (List.finRange K) (fun i => decide (price K ≤ v i))
  simp [List.mem_finRange] at eq
  rw [← eq]
  omega

end Simes
