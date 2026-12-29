import Simes.Primal

namespace Simes.Entropy

abbrev Seq := Nat → Q
def interval (a b : Nat) := List.range' a (b-a)
def seg (a b : Nat) (f : Seq) := total (interval a b) f

variable {a b k l m n j : Nat} {s z t c : Q} {P U : Seq}

@[simp] theorem mem_interval : l ∈ interval a b ↔ a ≤ l ∧ l < b := by
  simp only [interval,List.mem_range',Nat.one_mul]
  constructor
  · rintro ⟨i,hi,e⟩; omega
  · intro h; exact ⟨l-a,by omega,by omega⟩

@[simp] theorem seg_empty (a : Nat) (f : Seq) : seg a a f = 0 := by simp [seg,interval]

theorem seg_split (h : a ≤ k) (g : k ≤ b) (f : Seq) :
    seg a b f = seg a k f + seg k b f := by
  have e : interval a b = interval a k ++ interval k b := by
    have r := @List.range'_append_1 a (k-a) (b-k)
    rw [show a+(k-a) = k by omega, show k-a+(b-k) = b-a by omega] at r
    exact r.symm
  unfold seg
  rw [e,total_append]

theorem seg_cons (h : a < b) (f : Seq) : seg a b f = f a + seg (a+1) b f := by
  have e : interval a b = a :: interval (a+1) b := by
    unfold interval
    rw [show b-a = b-(a+1)+1 by omega, List.range'_succ]
  unfold seg
  rw [e,total_cons]

theorem seg_snoc (h : a ≤ b) (f : Seq) : seg a (b+1) f = seg a b f + f b := by
  rw [seg_split h (Nat.le_succ _), seg_cons (Nat.lt_succ_self _),seg_empty,Rat.add_zero]

theorem seg_congr {f g : Seq} (h : ∀ i, a ≤ i → i < b → f i = g i) : seg a b f = seg a b g :=
  total_congr fun i e => h i (mem_interval.mp e).1 (mem_interval.mp e).2

theorem seg_mono {f g : Seq} (h : ∀ i, a ≤ i → i < b → f i ≤ g i) : seg a b f ≤ seg a b g :=
  total_mono fun i e => h i (mem_interval.mp e).1 (mem_interval.mp e).2

theorem seg_nonneg {f : Seq} (h : ∀ i, a ≤ i → i < b → 0 ≤ f i) : 0 ≤ seg a b f :=
  total_nonneg fun i e => h i (mem_interval.mp e).1 (mem_interval.mp e).2

@[simp] theorem seg_zero (a b : Nat) : seg a b (fun _ => 0) = 0 := total_zero _
theorem seg_add (a b : Nat) (f g : Seq) :
    seg a b (fun i => f i+g i) = seg a b f + seg a b g := total_add _ _ _
theorem seg_sub (a b : Nat) (f g : Seq) :
    seg a b (fun i => f i-g i) = seg a b f - seg a b g := total_sub _ _ _
theorem seg_mul (a b : Nat) (c : Q) (f : Seq) :
    seg a b (fun i => c*f i) = c*seg a b f := total_mul _ _ _
theorem seg_right (a b : Nat) (c : Q) (f : Seq) :
    seg a b (fun i => f i*c) = seg a b f*c := by
  rw [seg_congr (g := fun i => c*f i) (fun _ _ _ => Rat.mul_comm _ _),seg_mul,Rat.mul_comm]

structure Group where
  n : Nat
  y : Seq
  w : Q
  hw : 0 ≤ w
  positive : ∀ i, 1 ≤ i → i ≤ n → 0 < y i
  ordered : ∀ i j, 1 ≤ i → i ≤ j → j ≤ n → y i ≤ y j

variable (G : Group)

def Group.D (i : Nat) := G.y (i+1) - G.y i
def Group.Y := G.y G.n

theorem Group.dpos (hi : 1 ≤ l) (hl : l < G.n) : 0 ≤ G.D l := by
  have := G.ordered l (l+1) hi (by omega) hl
  unfold D
  grind

theorem telescope (h : a ≤ b) : seg a b G.D = G.y b - G.y a := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    rw [this,seg_empty,Rat.sub_self]
  | succ b ih =>
    by_cases e : a = b+1
    · rw [e, seg_empty, Rat.sub_self]
    have hh : a ≤ b := by omega
    rw [seg_snoc hh,ih hh,Group.D]
    grind

def Mono (n : Nat) (P : Seq) := ∀ i j, 1 ≤ i → i ≤ j → j ≤ n → P i ≤ P j
def pos (x : Q) := max 0 x
def hinge (w s q : Q) := pos (s-q-w)

def f (m : Nat) (s : Q) (P : Seq) : Q :=
  if m = 0 then 0 else
  G.y m * max s (P m) - seg 1 m (fun l => G.D l*(P l+G.w)) +
    seg m G.n (fun l => G.D l * hinge G.w s (P l))

theorem monotone_fraction (hm : m ≤ G.n) (hs : s ≤ z) :
    f G m s P ≤ f G m z P := by
  by_cases e : m = 0
  · simp [e,f]
  have a := Rat.mul_le_mul_of_nonneg_left (show max s (P m) ≤ max z (P m) by grind)
    (Rat.le_of_lt (G.positive m (by omega) hm))
  have b : seg m G.n (fun l => G.D l * hinge G.w s (P l)) ≤
      seg m G.n (fun l => G.D l * hinge G.w z (P l)) := by
    apply seg_mono
    intro i hi hn
    exact Rat.mul_le_mul_of_nonneg_left (by unfold hinge pos; grind) (G.dpos (by omega) hn)
  simp only [f,e,↓reduceIte]
  grind_linarith

theorem f_floor (hp : 1 ≤ m) (hm : m ≤ G.n) :
    G.y m*P m - seg 1 m (fun l => G.D l*(P l+G.w)) ≤ f G m s P := by
  have a := Rat.mul_le_mul_of_nonneg_left (show P m ≤ max s (P m) by grind)
    (Rat.le_of_lt (G.positive m hp hm))
  have b : 0 ≤ seg m G.n (fun l => G.D l * hinge G.w s (P l)) := by
    apply seg_nonneg
    intro i hi hn
    exact Rat.mul_nonneg (G.dpos (by omega) hn) (by unfold hinge pos; grind)
  simp only [f,show m ≠ 0 by omega,↓reduceIte]
  grind_linarith

theorem eq1_nonneg (hp : 1 ≤ m) (hm : m ≤ G.n) (mono : Mono G.n P) (hw : G.w ≤ P m) :
    G.w*(2*G.y 1-G.y m) ≤ f G m 0 P := by
  apply Rat.le_trans _ (f_floor G hp hm)
  have a : seg 1 m (fun l => G.D l*(P l+G.w)) ≤
      seg 1 m (fun l => G.D l*(P m+G.w)) :=
    seg_mono fun i hi h => Rat.mul_le_mul_of_nonneg_left
      (Rat.add_le_add_right.mpr (mono i m hi (by omega) hm)) (G.dpos hi (by omega))
  rw [seg_right, telescope G hp] at a
  have := Rat.mul_le_mul_of_nonneg_left hw (Rat.le_of_lt (G.positive 1 (by omega) (by omega)))
  grind

theorem contribution_nonneg (hp : 1 ≤ m) (hm : m ≤ G.n) (mono : Mono G.n P)
    (hw : G.w ≤ P m) (narrow : G.Y ≤ 2*G.y 1) (hs : 0 ≤ s) : 0 ≤ f G m s P := by
  have := G.ordered m G.n hp hm (by omega)
  unfold Group.Y at narrow
  exact Rat.le_trans (Rat.mul_nonneg G.hw (by grind))
    (Rat.le_trans (eq1_nonneg G hp hm mono hw) (monotone_fraction G hm hs))

def atom (w : Q) (j l : Nat) : Q := if l < j then w else 1

theorem eq1_point_mass_lower (hj : 1 ≤ j) (hm : j ≤ m) (hn : m ≤ G.n) :
    G.y j - 2*G.w*(G.Y-G.y 1) ≤ f G m s (atom G.w j) := by
  apply Rat.le_trans _ (f_floor G (by omega) hn)
  rw [seg_split hj hm]
  have a : seg 1 j (fun l => G.D l*(atom G.w j l+G.w)) =
      (G.y j-G.y 1)*(G.w+G.w) := by
    rw [seg_congr (g := fun l => G.D l*(G.w+G.w))
      (by intro l _ hl; simp [atom,hl]),seg_right,telescope G hj]
  have b : seg j m (fun l => G.D l*(atom G.w j l+G.w)) =
      (G.y m-G.y j)*(1+G.w) := by
    rw [seg_congr (g := fun l => G.D l*(1+G.w))
      (by intro l hl _; simp [atom,Nat.not_lt.mpr hl]),seg_right,telescope G hm]
  rw [a,b,show atom G.w j m = 1 by simp [atom,Nat.not_lt.mpr hm]]
  have := Rat.mul_le_mul_of_nonneg_left (G.ordered j G.n hj (by omega) (by omega)) G.hw
  have := Rat.mul_le_mul_of_nonneg_left (G.ordered m G.n (by omega) hn (by omega)) G.hw
  unfold Group.Y
  grind

def tailChange (j : Nat) (s z : Q) (P : Seq) :=
  seg j G.n (fun l => G.D l * (hinge G.w z (P l) - hinge G.w s (P l)))

theorem tail_diff (j : Nat) (s z : Q) (P : Seq) :
    tailChange G j s z P = seg j G.n (fun l => G.D l * hinge G.w z (P l)) -
      seg j G.n (fun l => G.D l * hinge G.w s (P l)) := by
  rw [← seg_sub]
  exact seg_congr fun _ _ _ => by grind

def penalty (j : Nat) (s : Q) (P : Seq) :=
  if j = 1 then 0 else
    G.y (j-1)*pos (P (j-1)-s) + G.D (j-1)*pos (P (j-1)+G.w-s)

theorem max_pos (a b : Q) : max a b = a + pos (b-a) := by unfold pos; grind

theorem hinge_flip (s q w : Q) :
    q+w+hinge w s q = s+pos (q+w-s) := by unfold hinge pos; grind

def First (j : Nat) (s : Q) (P : Seq) :=
  j = 1 → s = 0 ∧ ∀ l, 1 ≤ l → l < G.n → 0 ≤ P l + G.w

theorem eq3_pre_division_identity (hj : 1 ≤ j) (hn : j ≤ G.n) (h0 : First G j s P) :
    f G j z P - f G (j-1) s P =
    G.y j*(z-s) + G.y j*pos (P j-z) + tailChange G j s z P - penalty G j s P := by
  rw [tail_diff]
  by_cases e : j = 1
  · subst j
    obtain ⟨hz,hp⟩ := h0 rfl
    have he : seg 1 G.n (fun l => G.D l * hinge G.w s (P l)) = 0 := by
      rw [← seg_zero 1 G.n]
      apply seg_congr
      intro l hl hu
      have := hp l hl hu
      rw [show hinge G.w s (P l) = 0 by unfold hinge pos; grind, Rat.mul_zero]
    rw [he]
    simp only [f,penalty,Nat.sub_self,Nat.one_ne_zero,↓reduceIte,seg_empty,max_pos,hz]
    grind
  cases j with
  | zero => omega
  | succ k =>
    have hp : 1 ≤ k := by omega
    have hk : k < G.n := hn
    simp only [f,penalty,Nat.succ_sub_one,e,Nat.succ_ne_zero,show k ≠ 0 by omega,↓reduceIte]
    rw [seg_snoc hp,seg_cons hk, max_pos z,max_pos s]
    have hh := hinge_flip s (P k) G.w
    have a : G.y (k+1) = G.y k + G.D k := by unfold Group.D; grind
    grind

theorem eq3_bound (hj : 1 ≤ j) (hn : j ≤ G.n) (h0 : First G j s P) :
    f G j z P - f G (j-1) s P ≤
    G.y j*(z-s) + G.y j*pos (P j-z) + tailChange G j s z P := by
  rw [eq3_pre_division_identity G hj hn h0]
  have : 0 ≤ penalty G j s P := by
    unfold penalty
    split
    · exact Rat.le_refl
    · exact Rat.add_nonneg
        (Rat.mul_nonneg (Rat.le_of_lt (G.positive _ (by omega) (by omega))) (by unfold pos; grind))
        (Rat.mul_nonneg (G.dpos (by omega) (by omega)) (by unfold pos; grind))
  grind_linarith

theorem tail_bounds (hj : 1 ≤ j) (hn : j ≤ G.n) (hs : s ≤ z) :
    0 ≤ tailChange G j s z P ∧ tailChange G j s z P ≤ (G.Y-G.y j)*(z-s) := by
  constructor
  · apply seg_nonneg
    intro l hl hu
    exact Rat.mul_nonneg (G.dpos (by omega) hu) (by unfold hinge pos; grind)
  · unfold Group.Y
    rw [← telescope G hn, ← seg_right]
    apply seg_mono
    intro l hl hu
    exact Rat.mul_le_mul_of_nonneg_left (by unfold hinge pos; grind) (G.dpos (by omega) hu)

theorem eq4_cutoff (hj : 1 ≤ j) (mono : Mono G.n P) (hs : s ≤ z)
    (cut : z ≤ P j + G.w ∨ z = s) : tailChange G j s z P = 0 := by
  rw [← seg_zero j G.n]
  apply seg_congr
  intro l hl hu
  have := mono j l hj hl (by omega)
  rw [show hinge G.w z (P l) = hinge G.w s (P l) by unfold hinge pos; grind,
    Rat.sub_self,Rat.mul_zero]

/-- Failure after subtracting a nonnegative dilution loss, evaluated at the
    same cumulative vector on the two sides of the move. -/
theorem eq4_failure (hj : 1 ≤ j) (hn : j ≤ G.n) (h0 : First G j s P)
    (mono : Mono G.n P) (hs : s ≤ z) (hz : P j ≤ z)
    {loss : Q} (hl : 0 ≤ loss)
    (fail : G.y j*(z-s) < f G j z P - f G (j-1) s P - loss) :
    0 < z-s ∧ P j + G.w < z ∧ loss < tailChange G j s z P := by
  have a := eq3_bound G (P := P) (z := z) hj hn h0
  rw [show pos (P j-z) = 0 by unfold pos; grind,Rat.mul_zero,Rat.add_zero] at a
  have p : loss < tailChange G j s z P := by grind_linarith
  have q : ¬(z ≤ P j + G.w ∨ z = s) := by
    intro e
    rw [eq4_cutoff G hj mono hs e] at p
    grind_linarith
  exact ⟨by grind,by grind,p⟩

/- Separate the affine pieces by cumulative coordinate. The top coordinate
   is fixed at one on the simplex, so it is kept outside the slope vector. -/
theorem singleton_sum (hp : 1 ≤ m) (hm : m ≤ n) (u : Q) :
    seg 1 n (fun l => if l = m then u else 0) + (if m = n then u else 0) = u := by
  rw [seg_split hp hm]
  have a : seg 1 m (fun l => if l = m then u else 0) = 0 := by
    rw [← seg_zero 1 m]; apply seg_congr; intro l ha hb; simp [show l ≠ m by omega]
  rw [a,Rat.zero_add]
  by_cases e : m = n
  · subst m; simp [Rat.zero_add]
  rw [seg_cons (show m < n by omega)]
  have b : seg (m+1) n (fun l => if l = m then u else 0) = 0 := by
    rw [← seg_zero (m+1) n]; apply seg_congr; intro l ha hb; simp [show l ≠ m by omega]
  simp [b,e,Rat.add_zero]

def piece (m : Nat) (s : Q) (P : Seq) (l : Nat) : Q :=
  if m = 0 then 0 else
  (if l = m then G.y m * max s (P m) else 0) +
  if l < m then 0-G.D l*(P l+G.w) else G.D l*hinge G.w s (P l)

def top (m : Nat) (s : Q) (P : Seq) :=
  if m ≠ 0 ∧ m = G.n then G.y m * max s (P m) else 0

theorem decompose (hm : m ≤ G.n) :
    f G m s P = seg 1 G.n (piece G m s P) + top G m s P := by
  by_cases e : m = 0
  · simp [e,f,top,show piece G 0 s P = fun _ => 0 by funext; simp [piece],Rat.zero_add]
  have hp : 1 ≤ m := by omega
  have a := singleton_sum hp hm (G.y m * max s (P m))
  let c := fun l => if l < m then 0-G.D l*(P l+G.w) else G.D l*hinge G.w s (P l)
  have b : seg 1 G.n c = 0-seg 1 m (fun l => G.D l*(P l+G.w)) +
      seg m G.n (fun l => G.D l*hinge G.w s (P l)) := by
    rw [seg_split hp hm,seg_congr (a := 1) (b := m) (f := c) (g := fun l => 0-G.D l*(P l+G.w))
      (by intro l _ hl; simp [c,hl]),seg_sub,seg_zero]
    congr 1
    apply seg_congr
    intro l hl _
    simp [c,Nat.not_lt.mpr hl]
  simp only [f,top,e,ne_eq,not_false_eq_true,true_and,↓reduceIte]
  have eq : piece G m s P = fun l => (if l = m then G.y m * max s (P m) else 0) + c l := by
    funext; simp [piece,e,c]
  rw [eq,seg_add,b]
  grind_linarith

def active (m : Nat) (t : Q) (P : Seq) (l : Nat) : Q :=
  if m = 0 then 0 else
  (if l = m ∧ P l < t then G.y m else 0) +
  (if m ≤ l ∧ P l+G.w < t then G.D l else 0)

def ceilingSlope (m l : Nat) : Q :=
  if m = 0 then 0 else if l < m then -G.D l else if l = m then G.y m else 0

def slope (m : Nat) (t : Q) (P : Seq) (l : Nat) : Q :=
  if m = 0 then 0 else if l < m then -G.D l else
  (if l = m ∧ t ≤ P l then G.y m else 0) -
  (if P l+G.w < t then G.D l else 0)

theorem slope_identity :
    slope G m t P l = ceilingSlope G m l - active G m t P l := by
  unfold slope ceilingSlope active
  grind

theorem active_nonneg (hl : 1 ≤ l) (hn : l < G.n) :
    0 ≤ active G m t P l := by
  have d := G.dpos hl hn
  have y := G.positive l hl (by omega)
  unfold active
  grind

theorem max_support (q r t : Q) :
    (if t ≤ q then (1 : Q) else 0)*(r-q) ≤ max t r - max t q := by
  split <;> simp only [Rat.zero_mul,Rat.one_mul] <;> grind

theorem hinge_support (w q r t : Q) :
    (if q+w < t then (-1 : Q) else 0)*(r-q) ≤ hinge w t r - hinge w t q := by
  split <;> simp only [Rat.zero_mul,Rat.neg_mul,Rat.one_mul,hinge,pos] <;> grind

theorem piece_support (hl : 1 ≤ l) (hn : l < G.n) :
    slope G m t P l * (U l-P l) ≤ piece G m t U l - piece G m t P l := by
  have d := Rat.mul_le_mul_of_nonneg_left (hinge_support G.w (P l) (U l) t) (G.dpos hl hn)
  have y := Rat.mul_le_mul_of_nonneg_left (max_support (P l) (U l) t)
    (Rat.le_of_lt (G.positive l hl (by omega)))
  by_cases e : m = 0
  · simp only [slope,piece,e,↓reduceIte]; grind
  by_cases a : l < m
  · have : l ≠ m := by omega
    simp only [slope,piece,e,a,this,↓reduceIte]
    grind
  by_cases b : l = m
  · subst m
    simp only [slope,piece,e,a,true_and,↓reduceIte]
    split at d <;> split at y <;> simp only [*,↓reduceIte] <;> grind_linarith
  simp only [slope,piece,e,a,b,false_and,↓reduceIte]
  split at d <;> grind

theorem supporting_slope (hm : m ≤ G.n) (h : U G.n = P G.n) :
    seg 1 G.n (fun l => slope G m t P l * (U l-P l)) ≤ f G m t U - f G m t P := by
  have a : top G m t U = top G m t P := by unfold top; grind
  rw [decompose G hm, decompose G hm,a]
  have b := seg_mono (a := 1) (b := G.n) (fun _ hl hn =>
    piece_support G (m := m) (t := t) (P := P) (U := U) hl hn)
  rw [seg_sub] at b
  grind_linarith

theorem eq1_convex (hm : m ≤ G.n) (h : U G.n = P G.n) {p : Q} (hp : 0 ≤ p) (hq : p ≤ 1) :
    f G m t (fun i => mix p (P i) (U i)) ≤ mix p (f G m t P) (f G m t U) := by
  let V := fun i => mix p (P i) (U i)
  have e : P G.n = V G.n := by unfold V mix; rw [h]; grind
  have a := Rat.mul_le_mul_of_nonneg_left (supporting_slope G (t := t) hm e) hp
  have b := Rat.mul_le_mul_of_nonneg_left (supporting_slope G (t := t) hm (h.trans e))
    (show 0 ≤ 1-p by grind)
  have eq : p*seg 1 G.n (fun l => slope G m t V l*(P l-V l)) +
      (1-p)*seg 1 G.n (fun l => slope G m t V l*(U l-V l)) = 0 := by
    rw [← seg_mul, ← seg_mul, ← seg_add, ← seg_zero 1 G.n]
    apply seg_congr
    intro i _ _
    unfold V mix
    grind
  change f G m t V ≤ _
  unfold mix
  grind

theorem max_loss {q u : Q} (hc : 0 ≤ c) (ht : 0 ≤ t) (hu : u ≤ q) :
    (if q < t then c*u else 0) ≤ max ((1+c)*t) q - max t q := by
  have h := Rat.mul_nonneg hc ht
  split
  · rename_i e
    have a := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hu (Rat.le_of_lt e)) hc
    grind
  · grind

theorem hinge_loss {q u : Q} (hc : 0 ≤ c) (ht : 0 ≤ t) (hu : u ≤ q) :
    (if q+G.w < t then c*u else 0) ≤ hinge G.w ((1+c)*t) q - hinge G.w t q := by
  have h := Rat.mul_nonneg hc ht
  have := G.hw
  split
  · rename_i e
    have a := Rat.mul_le_mul_of_nonneg_left (show u ≤ t by grind) hc
    unfold hinge pos
    grind
  · unfold hinge pos; grind

theorem piece_loss {u : Q} (hl : 1 ≤ l) (hn : l < G.n) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hu : u ≤ P l) :
    c*(u*active G m t P l) ≤ piece G m ((1+c)*t) P l - piece G m t P l := by
  have d := Rat.mul_le_mul_of_nonneg_left (hinge_loss G hc ht hu) (G.dpos hl hn)
  have y := Rat.mul_le_mul_of_nonneg_left (max_loss hc ht hu)
    (Rat.le_of_lt (G.positive l hl (by omega)))
  by_cases e : m = 0
  · simp only [active,piece,e,↓reduceIte]; grind
  by_cases a : l < m
  · have ne : l ≠ m := by omega
    simp only [active,piece,e,a,ne,show ¬ m ≤ l by omega,false_and,↓reduceIte]
    grind
  by_cases b : l = m
  · subst m
    simp only [active,piece,e,a,Nat.le_refl,true_and,↓reduceIte]
    split at d <;> split at y <;> simp only [*,↓reduceIte] <;> grind_linarith
  simp only [active,piece,e,a,b,show m ≤ l by omega,true_and,false_and,↓reduceIte]
  split at d <;> simp only [*,↓reduceIte] <;> grind_linarith

theorem label_loss (hm : m ≤ G.n) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hu : ∀ l, 1 ≤ l → l < G.n → U l ≤ P l) :
    c*seg 1 G.n (fun l => U l*active G m t P l) ≤ f G m ((1+c)*t) P - f G m t P := by
  have a : top G m t P ≤ top G m ((1+c)*t) P := by
    unfold top
    split
    · have := Rat.mul_nonneg hc ht
      exact Rat.mul_le_mul_of_nonneg_left (by grind) (Rat.le_of_lt (G.positive m (by omega) hm))
    · exact Rat.le_refl
  have b := seg_mono (a := 1) (b := G.n) (fun i hl hn =>
    piece_loss G (m := m) hl hn hc ht (hu i hl hn))
  rw [seg_mul,seg_sub] at b
  rw [decompose G hm,decompose G hm]
  grind_linarith

abbrev State := List (Nat × Q)
def Feasible (L : State) := ∀ a ∈ L, a.1 ≤ G.n ∧ 0 ≤ a.2
def W (L : State) (P : Seq) (l : Nat) := total L (fun a => active G a.1 a.2 P l)
def B (L : State) (l : Nat) := total L (fun a => ceilingSlope G a.1 l)
def d (L : State) (P : Seq) (l : Nat) := total L (fun a => slope G a.1 a.2 P l)
def objective (L : State) (P : Seq) := total L (fun a => f G a.1 a.2 P)
def loss (L : State) (P : Seq) (c : Q) :=
  total L (fun a => f G a.1 ((1+c)*a.2) P) - objective G L P

variable {L : State} {δ rate : Q}

theorem loss_bound (ha : Feasible G L) (hc : 0 ≤ c)
    (hu : ∀ l, 1 ≤ l → l < G.n → U l ≤ P l) :
    c*seg 1 G.n (fun l => U l*W G L P l) ≤ loss G L P c := by
  unfold W seg loss objective
  simp only [← total_mul, ← total_sub]
  rw [total_swap (interval 1 G.n) L]
  apply total_mono
  intro a h
  rw [total_mul]
  exact label_loss G (ha a h).1 hc (ha a h).2 hu

theorem eq5_loss (ha : Feasible G L) (hc : 0 ≤ c)
    (hp : ∀ l, 1 ≤ l → l < G.n → G.w ≤ P l) :
    c*seg 1 G.n (fun l => P l*W G L P l) ≤ loss G L P c ∧
    c*(G.w*seg 1 G.n (W G L P)) ≤ loss G L P c :=
  ⟨loss_bound G ha hc (fun _ _ _ => Rat.le_refl),
    by rw [← seg_mul]; exact loss_bound G ha hc hp⟩

theorem cancel_loss {v u r : Q} (hr : 0 < r) (hu : 0 < u) (h : (r*u)*v < δ*u) :
    v < δ/r := by
  apply (Rat.lt_div_iff hr).mpr
  exact Rat.lt_of_mul_lt_mul_right (by grind_linarith) (Rat.le_of_lt hu)

theorem eq5_dilution_bounds (ha : Feasible G L) (hw : 0 < G.w) (hr : 0 < rate)
    (hp : ∀ l, 1 ≤ l → l < G.n → G.w ≤ P l)
    {u : Q} (hu : 0 < u) (hl : loss G L P (rate*u) < δ*u) :
    seg 1 G.n (fun l => P l*W G L P l) < δ/rate ∧
    seg 1 G.n (W G L P) < δ/(rate*G.w) := by
  obtain ⟨a,b⟩ := eq5_loss G ha (Rat.le_of_lt (Rat.mul_pos hr hu)) hp
  exact ⟨cancel_loss hr hu (by grind_linarith),
    cancel_loss (Rat.mul_pos hr hw) hu (by grind_linarith)⟩

/-- Under failure at the post-move test vector, derive both strict bounds
    directly, with u here equal to the unscaled price times the purchase. -/
theorem dilution_of_failure (hj : 1 ≤ j) (hn : j ≤ G.n) (h0 : First G j s P)
    (mono : Mono G.n P) (hs : s ≤ z) (hz : P j ≤ z)
    (ha : Feasible G L) (hw : 0 < G.w) (hr : 0 < rate)
    (hp : ∀ l, 1 ≤ l → l < G.n → G.w ≤ P l)
    (width : G.Y-G.y j ≤ δ*G.y j)
    (fail : G.y j*(z-s) < f G j z P - f G (j-1) s P -
      loss G L P (rate*(G.y j*(z-s)))) :
    seg 1 G.n (fun l => P l*W G L P l) < δ/rate ∧
    seg 1 G.n (W G L P) < δ/(rate*G.w) := by
  have hy := G.positive j hj hn
  have hsz : 0 ≤ z-s := by grind
  have hc := Rat.mul_nonneg (Rat.le_of_lt hr) (Rat.mul_nonneg (Rat.le_of_lt hy) hsz)
  have hl := loss_bound G ha hc (P := P) (U := fun _ => 0)
    (fun l a b => Rat.le_trans G.hw (hp l a b))
  simp only [Rat.zero_mul,seg_zero,Rat.mul_zero] at hl
  obtain ⟨a,_,b⟩ := eq4_failure G hj hn h0 mono hs hz hl fail
  have h := (tail_bounds G (P := P) hj hn hs).2
  have := Rat.mul_le_mul_of_nonneg_right width hsz
  exact eq5_dilution_bounds G ha hw hr hp (Rat.mul_pos hy a) (by grind_linarith)

theorem eq6_subgradient (L : State) (P : Seq) (l : Nat) :
    d G L P l = B G L l - W G L P l := by
  unfold d B W
  rw [← total_sub]
  exact total_congr fun _ _ => slope_identity G

theorem objective_support (ha : Feasible G L) (h : U G.n = P G.n) :
    seg 1 G.n (fun l => d G L P l*(U l-P l)) ≤ objective G L U - objective G L P := by
  unfold seg d objective
  rw [← total_sub]
  have a := total_mono (l := L) fun i hi => supporting_slope G (t := i.2) (ha i hi).1 h
  unfold seg at a
  rw [total_swap L (interval 1 G.n)] at a
  apply Rat.le_trans _ a
  apply total_mono
  intro l _
  rw [Rat.mul_comm,← total_mul]
  exact total_mono fun _ _ => by rw [Rat.mul_comm]; exact Rat.le_refl

theorem eq6_comparison {old new : State} (hl : 1 ≤ l) (hn : l < G.n) :
    d G old P l - d G new U l ≤ W G new U l + pos (B G old l - B G new l) := by
  have h : 0 ≤ W G old P l := total_nonneg fun _ _ => active_nonneg G hl hn
  rw [eq6_subgradient,eq6_subgradient]
  unfold pos
  grind

theorem same_ceiling {old new : State} (h : old.map Prod.fst = new.map Prod.fst) (l : Nat) :
    B G old l = B G new l := by
  have a := congrArg (fun r => total r (fun m => ceilingSlope G m l)) h
  simpa only [B,total,List.map_map,Function.comp_def] using a

theorem one_drop (hj : 1 ≤ j) (hn : j ≤ G.n) (hl : 1 ≤ l) :
    pos (ceilingSlope G (j-1) l - ceilingSlope G j l) =
      (if l = j-1 then G.y j else 0) := by
  have y := G.positive j hj hn
  by_cases e : l = j-1
  · have a : G.D l = G.y j - G.y l := by
      unfold Group.D; rw [show l+1 = j by omega]
    unfold ceilingSlope pos
    grind
  unfold ceilingSlope pos
  grind

/-- The unchanged labels can have completely different fractions. Only their
    levels agree. Put the advancing label first in both enumerations. -/
theorem eq6_slope_drop_bound {old new : State} (hj : 1 ≤ j) (hn : j ≤ G.n)
    (h : old.map Prod.fst = new.map Prod.fst) :
    seg 1 G.n (fun l => pos (B G ((j-1,s)::old) l - B G ((j,t)::new) l)) ≤ G.Y := by
  have a : seg 1 G.n (fun l => pos (B G ((j-1,s)::old) l - B G ((j,t)::new) l)) =
      seg 1 G.n (fun l => if l = j-1 then G.y j else 0) := by
    apply seg_congr
    intro l hl _
    change pos (ceilingSlope G (j-1) l + B G old l - (ceilingSlope G j l + B G new l)) = _
    rw [same_ceiling G h, ← one_drop G hj hn hl]
    exact congrArg pos (by grind)
  rw [a]
  by_cases e : j = 1
  · have b : seg 1 G.n (fun l => if l = j-1 then G.y j else 0) = 0 := by
      rw [← seg_zero 1 G.n]
      apply seg_congr
      intro l hl _
      simp [show l ≠ j-1 by omega]
    rw [b]
    exact Rat.le_of_lt (G.positive G.n (by omega) (by omega))
  have b := singleton_sum (show 1 ≤ j-1 by omega) (show j-1 ≤ G.n by omega) (G.y j)
  simp only [show j-1 ≠ G.n by omega,↓reduceIte,Rat.add_zero] at b
  rw [b]
  exact G.ordered _ _ hj hn (Nat.le_refl _)

end Simes.Entropy
