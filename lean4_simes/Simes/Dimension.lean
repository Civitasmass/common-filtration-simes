import Simes.Exact

namespace Simes
open Tree
variable {K N : Nat}

/-- No internal node is already terminal. -/
def Stopped : Tree K → Vec K → Prop
  | leaf _ _, _ => True
  | branch p a b, v =>
    let u := join v (val (branch p a b))
    ¬ SimesHit u ∧ Stopped a u ∧ Stopped b u

def sole (v : Vec K) : Bool :=
  decide (K ≤ count (fun i => decide (price K ≤ v i))) &&
  !(List.range (K-1)).any fun r => decide (r+1 ≤ count (fun i => decide (price (r+1) ≤ v i)))

theorem sole_iff {v : Vec K} : sole v = true ↔
    (∀ i, price K ≤ v i) ∧ ∀ r, 0 < r → r < K → ¬ Hit v r := by
  rw [← hit_all]
  unfold sole Hit
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.any_eq_false,
    List.mem_range]
  constructor
  · rintro ⟨a,b⟩
    refine ⟨a,?_⟩
    intro r hp hk
    cases r with
    | zero => omega
    | succ r => exact b r (by omega)
  · rintro ⟨a,b⟩
    exact ⟨a,fun r hr => b (r+1) (by omega) (by omega)⟩

def soleMass : Tree K → Vec K → Q
  | leaf i y, v => if sole (join v (axis i y)) then 1 else 0
  | branch p a b, v =>
    let u := join v (val (branch p a b))
    mix p (soleMass a u) (soleMass b u)

def lower (h : Q) : Tree K → Vec K → Tree K
  | leaf i y, v => if sole (join v (axis i y)) then leaf i h else leaf i y
  | branch p a b, v =>
    let u := join v (val (branch p a b))
    branch p (lower h a u) (lower h b u)

theorem fresh {i : Fin K} {y : Q} {v : Vec K}
    (h : ¬ SimesHit v) (e : sole (join v (axis i y)) = true) :
    v i < price K ∧ price K ≤ y := by
  have all := (sole_iff.mp e).1
  have a : v i < price K := by
    apply Rat.not_le.mp
    intro hi
    apply h
    refine ⟨K, Nat.zero_lt_of_lt i.isLt, Nat.le_refl _,hit_all.mpr ?_⟩
    intro j
    by_cases hj : j = i
    · exact hj.symm ▸ hi
    have b := all j
    have p := price_pos (Nat.zero_lt_of_lt i.isLt)
    simp only [join,axis,hj,↓reduceIte] at b
    grind
  have b := all i
  simp only [join,axis,↓reduceIte] at b
  exact ⟨a,by grind⟩

/-- Every change is invisible above the first price, even to branches
    separating from a modified path. -/
theorem lower_keeps {t : Tree K} {v : Vec K} (hs : Stopped t v)
    (hv : ¬ SimesHit v) (h : Q) (i : Fin K) (hi : price K ≤ v i) :
    val (lower h t v) i = val t i := by
  induction t generalizing v with
  | leaf j y =>
    rw [lower]
    split
    · rename_i e
      have a := (fresh hv e).1
      have ne : i ≠ j := by intro eq; subst i; exact Rat.not_le.mpr a hi
      simp [val,axis,ne]
    · rfl
  | branch p a b ih jh =>
    let w := join v (val (branch p a b))
    have hw : price K ≤ w i := by unfold w join; grind
    rw [lower]
    change mix p (val (lower h a w) i) (val (lower h b w) i) = _
    unfold w
    rw [ih hs.2.1 hs.1 hw,jh hs.2.2 hs.1 hw]
    rfl

theorem lower_grid {p : Q} {a b : Tree K} {v : Vec K} (hs : Stopped (branch p a b) v)
    (h : Q) : GridLE (val (branch p a b)) (val (lower h (branch p a b) v)) := by
  intro i r hr hk hi
  have hh : price K ≤ join v (val (branch p a b)) i := by
    have := Rat.le_trans (price_anti hr hk) hi
    unfold join
    grind
  rw [lower]
  change price r ≤ mix _ _ _
  rw [lower_keeps hs.2.1 hs.1 h i hh, lower_keeps hs.2.2 hs.1 h i hh]
  exact hi

def Fallback (h : Q) (v : Vec K) := SimesHit v ∨ ∀ i, h ≤ v i

theorem lower_forces {t : Tree K} {v u : Vec K} {h : Q} (hh : h ≤ price K)
    (hs : Stopped t v) (hf : forcesSimes t v) (e : GridLE v u) :
    Forces (Fallback h) (lower h t v) u := by
  induction t generalizing u v with
  | leaf i y =>
    rw [lower]
    split
    · rename_i b
      apply Or.inr
      intro j
      by_cases hj : j = i
      · subst j; simp only [join,axis,↓reduceIte]; grind
      have a := (sole_iff.mp b).1 j
      have p := price_pos (Nat.zero_lt_of_lt i.isLt)
      simp only [join,axis,hj,↓reduceIte] at a
      have := e j K (Nat.zero_lt_of_lt i.isLt) (Nat.le_refl _) (by grind)
      unfold join
      grind
    · exact Or.inl (simes_mono (join_grid e (grid_refl _)) hf)
  | branch p a b ih jh =>
    have z := join_grid e (lower_grid hs h)
    exact ⟨ih hs.2.1 hf.1 z, jh hs.2.2 hf.2 z⟩

theorem lower_cost {t : Tree K} {v : Vec K} {h : Q} (hh : 0 ≤ h)
    (ht : validTree t) (hs : Stopped t v) (hv : ¬ SimesHit v) :
    validTree (lower h t v) ∧ cost (lower h t v) ≤ cost t - soleMass t v * (price K-h) := by
  induction t generalizing v with
  | leaf i y =>
    rw [lower,soleMass]
    split
    · rename_i e
      have := (fresh hv e).2
      exact ⟨hh,by rw [cost_leaf,cost_leaf]; grind⟩
    · exact ⟨ht,by grind⟩
  | branch p a b ih jh =>
    obtain ⟨hp,hq,ha,hb⟩ := ht
    obtain ⟨va,ca⟩ := ih ha hs.2.1 hs.1
    obtain ⟨vb,cb⟩ := jh hb hs.2.2 hs.1
    rw [lower,soleMass]
    refine ⟨⟨hp,hq,va,vb⟩,?_⟩
    have := Rat.mul_le_mul_of_nonneg_left ca (Rat.le_of_lt hp)
    have := Rat.mul_le_mul_of_nonneg_left cb (show 0 ≤ 1-p by grind)
    simp only [cost_branch,mix]
    grind

def embed (f : Fin K → Fin N) : Tree K → Tree N
  | leaf i y => leaf (f i) y
  | branch p a b => branch p (embed f a) (embed f b)

theorem embed_cost (f : Fin K → Fin N) (t : Tree K) : cost (embed f t) = cost t := by
  induction t <;> simp [embed, *]

theorem embed_valid (f : Fin K → Fin N) {t : Tree K} (h : validTree t) :
    validTree (embed f t) := by
  induction t with
  | leaf => exact h
  | branch p a b ih jh => exact ⟨h.1,h.2.1,ih h.2.2.1,jh h.2.2.2⟩

theorem embed_val {f : Fin K → Fin N} (hi : Injective f) (t : Tree K) (i : Fin K) :
    val (embed f t) (f i) = val t i := by
  induction t with
  | leaf j y =>
    have eq : f i = f j ↔ i = j := ⟨hi _ _,congrArg f⟩
    simp [embed,val,axis,eq]
  | branch => simp [embed,val, *]

theorem embed_miss (f : Fin K → Fin N) (t : Tree K) (j : Fin N) (hj : ∀ i, j ≠ f i) :
    val (embed f t) j = 0 := by
  induction t <;> simp [embed, val, axis, *, mix, Rat.zero_add]

theorem embed_forces {A : Vec K → Prop} {f : Fin K → Fin N} (hi : Injective f)
    {t : Tree K} {u : Vec K} {v w : Vec N}
    (he : ∀ a z, A a → (∀ i, a i ≤ z (f i)) → (∀ j, w j ≤ z j) → SimesHit z)
    (hf : Forces A t u) (e : ∀ i, u i ≤ v (f i)) (h : ∀ j, w j ≤ v j) :
    forcesSimes (embed f t) v := by
  have go (a : Tree K) (u : Vec K) (v : Vec N) (e : ∀ i, u i ≤ v (f i)) (i) :
      join u (val a) i ≤ join v (val (embed f a)) (f i) := by
    unfold join
    rw [embed_val hi]
    have := e i
    grind
  induction t generalizing u v with
  | leaf i y =>
    exact he _ _ hf (go (leaf i y) _ _ e) fun j => by have := h j; unfold join; grind
  | branch p a b ih jh =>
    let t := branch p a b
    have g : ∀ j, w j ≤ join v (val (embed f t)) j := fun j => by
      have := h j; unfold join; grind
    exact ⟨ih hf.1 (go t u v e) g,jh hf.2 (go t u v e) g⟩

theorem embed_hit {f : Fin K → Fin N} (hi : Injective f) (hk : K ≤ N)
    {a : Vec K} {z : Vec N} (ha : SimesHit a) (e : ∀ i, a i ≤ z (f i)) : SimesHit z := by
  obtain ⟨r,hp,hr,b⟩ := ha
  exact ⟨r,hp,Nat.le_trans hr hk, Nat.le_trans b (count_embed f hi fun i h =>
    decide_eq_true (Rat.le_trans (of_decide_eq_true h) (e i)))⟩


theorem zero_misses : ¬ SimesHit (zero : Vec K) := by
  rintro ⟨r,hp,_,h⟩
  obtain ⟨i,_,e⟩ := List.countP_pos_iff.mp (Nat.lt_of_lt_of_le hp h)
  exact Rat.not_le.mpr (price_pos hp) (of_decide_eq_true e)

theorem step_algebra (hk : 0 < K) {c P : Q} (hc : price K ≤ c) (hP : 0 < P) :
    let h := price (K+1)
    let p := h/c
    let D := P/((K : Q)*((K : Q)+1)^2)
    0 < p ∧ p < 1 ∧ p*c = h ∧ 0 < D ∧ D ≤ (1-p)*(P*(price K - h)) := by
  have k := Rat.natCast_pos.mpr hk
  have a := price_pos hk
  have b := price_pos (Nat.succ_pos K)
  have d : 0 < c := by grind
  have k1 : 0 < (K : Q)+1 := by grind
  have e : price K - price (K+1) = price (K+1)*price K := by
    simp only [price,Rat.natCast_add,Rat.natCast_ofNat]
    grind
  have f : price (K+1) < price K := by
    have := Rat.mul_pos b a
    grind_linarith
  have eq : P/((K : Q)*((K : Q)+1)^2) =
      price (K+1)*(P*(price K-price (K+1))) := by
    rw [e]
    simp only [price,Rat.natCast_add,Rat.natCast_ofNat,Rat.pow_succ,Rat.pow_zero,
      Rat.div_def,Rat.inv_mul_rev]
    grind
  have hpos := Rat.mul_pos hP (show 0 < price K - price (K+1) by grind)
  dsimp only
  rw [eq]
  refine ⟨(Rat.lt_div_iff d).mpr (by grind), (Rat.div_lt_iff d).mpr (by grind),
    Rat.div_mul_cancel (Rat.ne_of_gt d), Rat.mul_pos b hpos, ?_⟩
  apply Rat.mul_le_mul_of_nonneg_right _ (Rat.le_of_lt hpos)
  have hh : 0 ≤ 1-price (K+1) := by
    have h1 : price K ≤ 1 := by
      have t := price_anti (show 0 < 1 by decide) hk
      exact Rat.le_trans t (show price 1 ≤ 1 by decide +kernel)
    grind
  have hle := Rat.mul_le_mul_of_nonneg_left hc hh
  have pd : (price (K+1)/c)*c = price (K+1) := Rat.div_mul_cancel (Rat.ne_of_gt d)
  have q : price (K+1)/c ≤ 1-price (K+1) :=
    Rat.le_of_mul_le_mul_right (by rw [pd]; grind) d
  grind_linarith

/-- The lowering step works for every stopped forcing tree with the indicated
    root crossing and positive sole-rank mass. Optimality is only needed to
    identify the two costs with game values. -/
theorem dimension_witness (hk : 0 < K) {t : Tree K} (ht : validTree t)
    (hf : forcesSimes t zero) (hs : Stopped t zero)
    (hc : price K ≤ val t ⟨0,hk⟩) (hm : 0 < soleMass t zero) :
    ∃ u : Tree (K+1), validTree u ∧ forcesSimes u zero ∧
    cost u ≤ cost t - soleMass t zero / ((K : Q)*((K : Q)+1)^2) ∧
    cost t - soleMass t zero / ((K : Q)*((K : Q)+1)^2) < cost t := by
  let h := price (K+1)
  let p := h / val t ⟨0,hk⟩
  let a := embed Fin.castSucc t
  let b := embed Fin.succ (lower h t zero)
  let u := branch p a b
  obtain ⟨hp,hq,eq,hpos,hsav⟩ := step_algebra hk hc hm
  obtain ⟨hl,cl⟩ := lower_cost (Rat.le_of_lt (price_pos (Nat.succ_pos K))) ht hs zero_misses
  have ia : Injective (@Fin.castSucc K) := fun _ _ e => Fin.castSucc_inj.mp e
  have ib : Injective (@Fin.succ K) := fun _ _ e => Fin.succ_inj.mp e
  refine ⟨u,⟨hp,hq,embed_valid _ ht,embed_valid _ hl⟩,?_,?_,by grind_linarith⟩
  · let w := join zero (val u)
    have raised : h ≤ w 0 := by
      have ea : val a 0 = val t ⟨0,hk⟩ := embed_val ia t ⟨0,hk⟩
      have eb : val b 0 = 0 := embed_miss _ _ _ (by intro i e; have := congrArg Fin.val e; simp at this)
      change h ≤ max 0 (mix p (val a 0) (val b 0))
      rw [ea,eb]
      change p * val t ⟨0,hk⟩ = h at eq
      unfold mix
      grind
    have nonneg (j) : 0 ≤ w j := by unfold w join zero; grind
    have hn : ∀ j, w j ≤ w j := fun _ => Rat.le_refl
    have en (v : Vec K) (z : Vec (K+1)) (hv : Fallback h v) (e : ∀ i, v i ≤ z i.succ)
        (g : ∀ j, w j ≤ z j) : SimesHit z := by
      rcases hv with hit|low
      · exact embed_hit ib (by omega) hit e
      refine ⟨K+1,by omega,Nat.le_refl _,hit_all.mpr ?_⟩
      intro i
      induction i using Fin.cases with
      | zero => exact Rat.le_trans raised (g _)
      | succ i => exact Rat.le_trans (low i) (e i)
    have f := lower_forces (price_anti hk (Nat.le_succ K)) hs hf (grid_refl _)
    exact ⟨embed_forces ia (fun _ _ h e _ => embed_hit ia (by omega) h e)
      hf (fun _ => nonneg _) hn, embed_forces ib en f (fun _ => nonneg _) hn⟩
  · unfold u a b
    rw [cost_branch,embed_cost,embed_cost]
    have := Rat.mul_le_mul_of_nonneg_left cl (show 0 ≤ 1-p by unfold p h; grind)
    unfold p h mix at *
    grind

theorem strict_monotonicity_step (hk : 0 < K) {t : Tree K} {u : Tree (K+1)}
    (ht : Optimal t) (hu : Optimal u) (hs : Stopped t zero)
    (hc : price K ≤ val t ⟨0,hk⟩) (hm : 0 < soleMass t zero) :
    cost u ≤ cost t - soleMass t zero / ((K : Q)*((K : Q)+1)^2) ∧
    cost t - soleMass t zero / ((K : Q)*((K : Q)+1)^2) < cost t := by
  obtain ⟨a,ha,hf,he,hl⟩ := dimension_witness hk ht.1 ht.2.1 hs hc hm
  exact ⟨Rat.le_trans (hu.2.2 a ha hf) he,hl⟩

end Simes
