import Simes.Game

namespace Simes
open Tree
variable {n K : Nat}

def Corner (x : Vec K) : Prop :=
  ∀ i, 0 ≤ x i ∧ ((i.val+1 : Nat) : Q)*x i < 1

/-- A fixed labeling suffices even for unsorted x. -/
def Enlarged (x v : Vec K) : Prop := SimesHit v ∨ ∀ i, x i ≤ v i

def pSplit (i : Fin n) : Q := ((i.val+1 : Nat) : Q) / ((i.val+2 : Nat) : Q)
def height (i : Fin n) := price (i.val+2)
def endpoint (i : Fin n) : Tree (n+1) := leaf i.castSucc (price (i.val+1))
def qSplit (i : Fin n) (x : Vec (n+1)) := height i / max (height i) (x i.castSucc)

theorem split_spec (i : Fin n) :
    0 < pSplit i ∧ pSplit i < 1 ∧ pSplit i * price (i.val+1) = height i := by
  have a : 0 < ((i.val+1 : Nat) : Q) := Rat.natCast_pos.mpr (by omega)
  have b : 0 < ((i.val+2 : Nat) : Q) := Rat.natCast_pos.mpr (by omega)
  have c : ((i.val+1 : Nat) : Q) < ((i.val+2 : Nat) : Q) :=
    Rat.natCast_lt_natCast.mpr (by omega)
  unfold pSplit height price
  exact ⟨(Rat.lt_div_iff b).mpr (by grind), (Rat.div_lt_iff b).mpr (by grind), by grind⟩

theorem split_bounds (i : Fin n) {x : Vec (n+1)} (hx : Corner x) :
    pSplit i < qSplit i x ∧ qSplit i x ≤ 1 ∧
    x i.castSucc ≤ pSplit i / qSplit i x * price (i.val+1) := by
  obtain ⟨hp, hp', he⟩ := split_spec i
  have hh : 0 < height i := price_pos (by omega)
  have ht : 0 < price (i.val+1) := price_pos (by omega)
  have e := Rat.mul_lt_mul_of_pos_right hp' ht
  have hxi : x i.castSucc < price (i.val+1) :=
    (Rat.lt_div_iff' (Rat.natCast_pos.mpr (by omega : 0 < i.val+1))).mpr (hx i.castSucc).2
  let m := max (height i) (x i.castSucc)
  have hm : 0 < m := by unfold m; grind
  have hm' : m < price (i.val+1) := by unfold m; grind
  have hl : pSplit i < qSplit i x :=
    (Rat.lt_div_iff hm).mpr (by rw [← he]; exact Rat.mul_lt_mul_of_pos_left hm' hp)
  have hu : qSplit i x ≤ 1 := Rat.not_lt.mp fun h => by
    have := (Rat.lt_div_iff hm).mp h
    unfold m at *
    grind
  have hq : 0 < qSplit i x := by grind
  have em : qSplit i x * m = height i := Rat.div_mul_cancel (Rat.ne_of_gt hm)
  have eq : pSplit i / qSplit i x * price (i.val+1) = m := by grind
  exact ⟨hl, hu, by rw [eq]; unfold m; grind⟩

def reroute (p q : Q) (a b c : Tree K) : Tree K :=
  let mid := branch (p/q) a c
  if q = 1 then mid else branch q mid b

theorem reroute_val {p q : Q} (hq : 0 < q) (a b c : Tree K) (i : Fin K) :
    val (reroute p q a b c) i =
      mix p (val a i) (val b i) + (q-p)*(val c i - val b i) := by
  unfold reroute
  split <;> simp only [val,mix] <;> grind

theorem reroute_valid {p q : Q} {a b c : Tree K} (hp : 0 < p) (h : p < q) (hq : q ≤ 1)
    (ha : validTree a) (hb : validTree b) (hc : validTree c) :
    validTree (reroute p q a b c) := by
  have hq' : 0 < q := by grind
  have hm : validTree (branch (p/q) a c) :=
    ⟨(Rat.lt_div_iff hq').mpr (by grind), (Rat.div_lt_iff hq').mpr (by grind), ha, hc⟩
  unfold reroute
  split
  · exact hm
  · exact ⟨hq', by grind, hm,hb⟩

/-- A path zipper stores only the untouched siblings, with designated right
    turns represented by mark. The old tree is reconstructed exactly. -/
inductive Path (n : Nat) where
  | tip
  | left (p : Q) (tail : Path n) (b : Tree (n+1))
  | right (p : Q) (a : Tree (n+1)) (tail : Path n)
  | mark (i : Fin n) (tail : Path n)

namespace Path

def old : Path n → Tree (n+1)
  | tip => leaf (Fin.last n) (price (n+1))
  | left p s b => branch p s.old b
  | right p a s => branch p a s.old
  | mark i s => branch (pSplit i) (endpoint i) s.old

def mass : Path n → Q
  | tip => 1
  | left p s _ => p*s.mass
  | right p _ s => (1-p)*s.mass
  | mark i s => (1-pSplit i)*s.mass

def marks : Path n → List (Fin n)
  | tip => []
  | left _ s _ | right _ _ s => s.marks
  | mark i s => i::s.marks

def low (t : Tree (n+1)) := val t (Fin.last n) < price (n+1)

def guard : Path n → Bool
  | tip => true
  | left p s b => decide (val (branch p s.old b) (Fin.last n) < price (n+1)) && s.guard
  | right p a s => decide (val (branch p a s.old) (Fin.last n) < price (n+1)) && s.guard
  | mark i s => decide (val (branch (pSplit i) (endpoint i) s.old) (Fin.last n) < price (n+1)
      ∧ val s.old i.castSucc = 0 ∧
        val (branch (pSplit i) (endpoint i) s.old) i.castSucc = height i) && s.guard

def modify (x : Vec (n+1)) : Path n → Tree (n+1)
  | tip => leaf (Fin.last n) (x (Fin.last n))
  | left p s b => branch p (s.modify x) b
  | right p a s => branch p a (s.modify x)
  | mark i s => reroute (pSplit i) (qSplit i x) (endpoint i) s.old (s.modify x)

def factors (x : Vec (n+1)) : List (Fin n) → Q
  | [] => 1
  | i::l => ((qSplit i x - pSplit i)/(1-pSplit i))*factors x l

def gain (s : Path n) (x : Vec (n+1)) :=
  s.mass * (price (n+1) - x (Fin.last n)) * factors x s.marks

theorem gain_mark (i : Fin n) (s : Path n) (x : Vec (n+1)) :
    (mark i s).gain x = (qSplit i x - pSplit i)*s.gain x := by
  have h := (split_spec i).2.1
  have e : 1-pSplit i ≠ 0 := by grind
  simp only [gain,mass,marks,factors]
  grind

theorem effects (s : Path n) {x : Vec (n+1)} (hx : Corner x) (ht : validTree s.old) :
    validTree (s.modify x) ∧ 0 < s.mass ∧ 0 < s.gain x ∧
    ∀ j, val (s.modify x) j = val s.old j - axis (Fin.last n) (s.gain x) j := by
  induction s with
  | tip =>
    have hx' : x (Fin.last n) < price (n+1) :=
      (Rat.lt_div_iff' (Rat.natCast_pos.mpr (by omega : 0 < n+1))).mpr (hx (Fin.last n)).2
    refine ⟨(hx _).1, by exact show (0 : Q) < 1 by decide, ?_, ?_⟩
    · simp only [gain, mass, marks, factors, Rat.one_mul, Rat.mul_one]
      grind
    · intro j
      simp only [old,modify,val,axis,gain,mass,marks,factors]
      split <;> grind
  | left p s b ih =>
    obtain ⟨hp,hq,ha,hb⟩ := ht
    obtain ⟨hv,hm,hg,e⟩ := ih ha
    have a (x : Vec (n+1)) : (left p s b).gain x = p*s.gain x := by
      simp only [gain,mass,marks]; grind
    refine ⟨⟨hp,hq,hv,hb⟩, Rat.mul_pos hp hm, by rw [a]; exact Rat.mul_pos hp hg, ?_⟩
    intro j
    simp only [a, modify,old,val,e]
    unfold axis mix
    split <;> grind
  | right p a s ih =>
    obtain ⟨hp,hq,ha,hb⟩ := ht
    obtain ⟨hv,hm,hg,e⟩ := ih hb
    have u : 0 < 1-p := by grind
    have y (x : Vec (n+1)) : (right p a s).gain x = (1-p)*s.gain x := by
      simp only [gain,mass,marks]; grind
    refine ⟨⟨hp,hq,ha,hv⟩, Rat.mul_pos u hm, by rw [y]; exact Rat.mul_pos u hg, ?_⟩
    intro j
    simp only [y, modify,old,val,e]
    unfold axis mix
    split <;> grind
  | mark i s ih =>
    obtain ⟨hp,hp',ha,hb⟩ := ht
    obtain ⟨hv,hm,hg,e⟩ := ih hb
    obtain ⟨hl,hu,_⟩ := split_bounds i hx
    refine ⟨reroute_valid hp hl hu ha hb hv, Rat.mul_pos (by grind) hm, ?_, ?_⟩
    · rw [gain_mark]; exact Rat.mul_pos (by grind) hg
    intro j
    rw [gain_mark, modify, reroute_val (by grind),old,val,e]
    unfold axis
    split <;> grind

theorem keeps_grid (s : Path n) {x : Vec (n+1)} (hx : Corner x) (ht : validTree s.old)
    (hl : low s.old) : GridLE (val s.old) (val (s.modify x)) := by
  intro i r hr hk hv
  by_cases e : i = Fin.last n
  · subst i
    have := Rat.le_trans (price_anti hr hk) hv
    exact False.elim (Rat.not_le.mpr hl this)
  rw [(effects s hx ht).2.2.2, axis]
  simp only [e, ↓reduceIte]
  grind

def Prior (s : Path n) (x v : Vec (n+1)) :=
  ∀ i : Fin n, i ∉ s.marks → x i.castSucc ≤ v i.castSucc

theorem prior_join {s : Path n} {x v : Vec (n+1)} (e : Prior s x v) (a : Vec (n+1)) :
    Prior s x (join v a) := by
  intro i hi
  have := e i hi
  unfold join
  grind

theorem intermediate {x : Vec (n+1)} (hx : Corner x) (i : Fin n) {c : Tree (n+1)}
    (hc : validTree c) :
    x i.castSucc ≤ val (branch (pSplit i / qSplit i x) (endpoint i) c) i.castSucc := by
  obtain ⟨hl,_,e⟩ := split_bounds i hx
  have h := (split_spec i).1
  have hr : pSplit i / qSplit i x < 1 :=
    (Rat.div_lt_iff (by grind)).mpr (by grind)
  have a := Rat.mul_nonneg (show 0 ≤ 1-pSplit i/qSplit i x by grind) (valid_nonneg hc i.castSucc)
  simp only [val,endpoint,axis,↓reduceIte,mix]
  grind_linarith

theorem forcing (s : Path n) {x u v : Vec (n+1)} (hx : Corner x) (ht : validTree s.old)
    (hg : s.guard = true) (hf : forcesSimes s.old u) (h : GridLE u v) (e : Prior s x v) :
    Forces (Enlarged x) (s.modify x) v := by
  have inc : ∀ w, SimesHit w → Enlarged x w := fun _ a => Or.inl a
  induction s generalizing u v with
  | tip =>
    apply Or.inr
    intro i
    induction i using Fin.lastCases with
    | last => simp only [join,axis,↓reduceIte]; grind
    | cast i =>
      have := e i (by simp [marks])
      unfold join
      grind
  | left p s b ih =>
    simp only [guard,Bool.and_eq_true,decide_eq_true_eq] at hg
    have g := join_grid h (keeps_grid (left p s b) hx ht hg.1)
    exact ⟨ih ht.2.2.1 hg.2 hf.1 g (prior_join (s := s) e _), forces_extend inc hf.2 g⟩
  | right p a s ih =>
    simp only [guard,Bool.and_eq_true,decide_eq_true_eq] at hg
    have g := join_grid h (keeps_grid (right p a s) hx ht hg.1)
    exact ⟨forces_extend inc hf.1 g, ih ht.2.2.2 hg.2 hf.2 g (prior_join (s := s) e _)⟩
  | mark i s ih =>
    simp only [guard,Bool.and_eq_true,decide_eq_true_eq] at hg
    let mid := branch (pSplit i / qSplit i x) (endpoint i) (s.modify x)
    let w := join u (val (mark i s).old)
    have g := join_grid h (keeps_grid (mark i s) hx ht hg.1.1)
    have go (z : Vec (n+1)) (a : GridLE w z) (b : Prior (mark i s) x z)
        (c : x i.castSucc ≤ z i.castSucc) :
        Forces (Enlarged x) (endpoint i) z ∧ Forces (Enlarged x) (s.modify x) z := by
      refine ⟨forces_extend inc hf.1 a, ih ht.2.2.2 hg.2 hf.2 a ?_⟩
      intro j hj
      by_cases eq : j = i
      · exact eq.symm ▸ c
      exact b j (by simp [marks, eq, hj])
    have high : x i.castSucc ≤ val mid i.castSucc :=
      intermediate hx i (effects s hx ht.2.2.2).1
    have record (z) : x i.castSucc ≤ join z (val mid) i.castSucc := by unfold join; grind
    change GridLE w (join v (val (reroute _ _ _ _ _))) at g
    rw [modify]
    unfold reroute at g ⊢
    split
    · rename_i eq
      simp only [eq,↓reduceIte] at g high ⊢
      apply go _ g (prior_join e _)
      unfold mid at high
      rw [eq] at high
      unfold join
      grind
    · rename_i ne
      simp only [ne,↓reduceIte] at g
      refine ⟨go _ ?_ (prior_join (prior_join e _) _) (record _), forces_extend inc hf.2 g⟩
      intro j r hr hk hw
      have a := g j r hr hk hw
      unfold join at *
      grind

end Path

structure HasSpine (t : Tree (n+1)) (π : Q) where
  path : Path n
  tree : path.old = t
  mass : path.mass = π
  order : path.marks = List.finRange n
  checked : path.guard = true

def splice {t : Tree (n+1)} {π : Q} (s : HasSpine t π) (x : Vec (n+1)) := s.path.modify x

def saving (π : Q) (x : Vec (n+1)) :=
  π * (price (n+1) - x (Fin.last n)) * Path.factors x (List.finRange n)

theorem branch_perturbation_theorem {t : Tree (n+1)} {π : Q}
    (ht : validTree t) (hf : forcesSimes t zero) (s : HasSpine t π)
    {x : Vec (n+1)} (hx : Corner x) :
    validTree (splice s x) ∧ Forces (Enlarged x) (splice s x) zero ∧
    0 < π ∧ 0 < saving π x ∧ cost (splice s x) = cost t - saving π x ∧
    cost (splice s x) < cost t := by
  rw [← s.tree] at ht hf
  obtain ⟨hv,hm,hg,e⟩ := s.path.effects hx ht
  have eq : s.path.gain x = saving π x := by rw [Path.gain,s.mass,s.order]; rfl
  rw [s.mass] at hm
  rw [eq] at hg
  have cf : cost (splice s x) = cost t - saving π x := by
    unfold cost splice sum
    rw [show val (s.path.modify x) =
      fun i => val s.path.old i - axis (Fin.last n) (s.path.gain x) i from funext e,
      total_sub,eq,s.tree]
    exact congrArg (_ - ·) (sum_axis _ _)
  refine ⟨hv, s.path.forcing hx ht s.checked hf (grid_refl _) ?_, hm,hg,cf,by grind_linarith⟩
  intro i hi
  exact False.elim (hi (s.order.symm ▸ List.mem_finRange i))

end Simes
