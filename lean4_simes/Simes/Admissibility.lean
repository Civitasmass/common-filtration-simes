import Simes.Exact
import Simes.Words

namespace Simes
variable {K : Nat}

/-- Sorting turns every missed peak vector into a corner in rank order. -/
theorem sorted_corner {v : Vec K} (hv : ∀ i, 0 ≤ v i) (miss : ¬ SimesHit v) :
    ∃ σ : Fin K → Fin K, Injective σ ∧ Corner (v ∘ σ) := by
  let cmp := fun i j => decide (v j ≤ v i)
  let l := (List.finRange K).mergeSort cmp
  have len : l.length = K := by simp [l]
  have nd : l.Nodup := (List.mergeSort_perm _ cmp).symm.nodup (List.nodup_finRange _)
  have order : l.Pairwise (fun i j => cmp i j = true) := by
    apply List.pairwise_mergeSort
    · intro i j k h g
      exact decide_eq_true (Rat.le_trans (of_decide_eq_true g) (of_decide_eq_true h))
    · intro i j
      simp only [cmp,Bool.or_eq_true,decide_eq_true_eq]
      exact Rat.le_total
  let σ := fun i : Fin K => l[i.val]'(by rw [len]; exact i.isLt)
  have inj : Injective σ := fun _ _ e => Fin.ext (nd.getElem_inj.mp e)
  refine ⟨σ,inj,fun i => ⟨hv _,?_⟩⟩
  apply Rat.not_le.mp
  intro e
  have big := (price_iff (Nat.succ_pos i.val)).mpr e
  apply miss
  refine ⟨i.val+1, Nat.succ_pos _,i.isLt,?_⟩
  let f := fun j : Fin (i.val+1) => σ ⟨j.val,by omega⟩
  have one : i.val+1 = count (fun _ : Fin (i.val+1) => true) := by simp [count]
  apply Nat.le_trans (Nat.le_of_eq one)
  apply count_embed f
  · exact fun a b hab => Fin.ext (congrArg (@Fin.val K) (inj _ _ hab))
  intro j _
  apply decide_eq_true
  by_cases hj : j.val = i.val
  · have a : f j = σ i := congrArg σ (Fin.ext hj)
    rw [a]
    exact big
  have rel := List.pairwise_iff_getElem.mp order j.val i.val (by omega) (by omega) (by omega)
  exact Rat.le_trans big (of_decide_eq_true rel)

theorem forces_imp {A B : Vec K → Prop} {t : Tree K} {v : Vec K}
    (e : ∀ z, A z → B z) (h : Forces A t v) : Forces B t v := by
  induction t generalizing v with
  | leaf => exact e _ h
  | branch _ _ _ ih jh => exact ⟨ih h.1,jh h.2⟩

namespace Merger
abbrev Fn (K : Nat) := Vec K → Q

def Cube (p : Vec K) := ∀ i, 0 ≤ p i ∧ p i ≤ 1
def Symmetric (F : Fn K) := ∀ p, Cube p → ∀ σ, Injective σ → F (p ∘ σ) = F p
def Increasing (F : Fn K) :=
  ∀ p q, Cube p → Cube q → (∀ i, p i ≤ q i) → F p ≤ F q

def pvals (scale : Q) (v : Vec K) : Vec K := fun i => 1 / max 1 (scale*v i)

/-- The rejection region of min(1, min_r (K/g) p_(r)/r) at level α. -/
def Reject (g α : Q) (p : Vec K) :=
  ∃ r, 0 < r ∧ r ≤ K ∧ r ≤ count (fun i => decide ((K : Q)*p i ≤ (r : Q)*(α*g)))

/-- Necessary validity test. Activate the scaled tree with probability a,
    choose a uniform cyclic relabeling, and otherwise give every label zero.
    The cost inequality clears the denominator K in each coordinate mean. -/
def Passes (A : Q → Vec K → Prop) :=
  ∀ (t : Tree K) (a scale α : Q), validTree t → 0 ≤ a → a ≤ 1 →
    0 < scale → 0 < α → α < 1 →
    (∀ i, a*scale*sum (fun j => val t (rotate j i)) ≤ (K : Q)) →
    (∀ j, Forces (fun v => A α (pvals scale v ∘ rotate j)) t zero) → a ≤ α

def PassesFiniteTests (F : Fn K) := Passes (fun α p => F p ≤ α)

def Admissible (K : Nat) (g : Q) :=
  ∀ F : Fn K, Symmetric F → Increasing F → PassesFiniteTests F →
  (∀ α, 0 < α → α < 1 → ∀ p, Cube p → Reject g α p → F p ≤ α) →
  ∀ α, 0 < α → α < 1 → ∀ p, Cube p → F p ≤ α → Reject g α p

theorem pv_cube (scale : Q) (v : Vec K) : Cube (pvals scale v) := by
  intro i
  have hp : 0 < max 1 (scale*v i) := by grind
  exact ⟨Rat.le_of_lt ((Rat.lt_div_iff hp).mpr (by grind)),
    Rat.not_lt.mp fun e => by have := (Rat.lt_div_iff hp).mp e; grind⟩

theorem pv_hit {scale g α : Q} (hs : 0 < scale) (eq : scale*(α*g) = (K : Q))
    {v : Vec K} (h : SimesHit v) : Reject g α (pvals scale v) := by
  obtain ⟨r,hr,hk,hc⟩ := h
  refine ⟨r,hr,hk, Nat.le_trans hc (count_mono ?_)⟩
  intro i hi
  apply decide_eq_true
  have a := (price_iff hr).mp (of_decide_eq_true hi)
  have hk' := Rat.natCast_pos.mpr (Nat.lt_of_lt_of_le hr hk)
  have hb : 0 < α*g := (Rat.mul_pos_iff_of_pos_left hs).mp (by rw [eq]; exact hk')
  have h1 := Rat.mul_le_mul_of_nonneg_left a (Rat.le_of_lt hs)
  let m := max 1 (scale*v i)
  have h2 := Rat.mul_le_mul_of_nonneg_left (show scale*v i ≤ m by unfold m; grind)
    (Rat.natCast_nonneg (a := r))
  have h3 := Rat.mul_le_mul_of_nonneg_right (show scale ≤ (r : Q)*m by grind_linarith)
    (Rat.le_of_lt hb)
  have hm : 0 < m := by unfold m; grind
  have e : pvals scale v i*m = 1 := Rat.div_mul_cancel (Rat.ne_of_gt hm)
  apply Rat.le_of_mul_le_mul_right _ hm
  rw [Rat.mul_assoc,e,Rat.mul_one,← eq]
  grind_linarith

theorem reciprocal_corner {p : Vec K} {g α scale : Q}
    (hk : 0 < K) (hs : 0 < scale) (hb : 0 < α*g) (eq : scale*(α*g) = (K : Q))
    (hp : Cube p) (miss : ¬ Reject g α p) :
    ∃ σ : Fin K → Fin K, Injective σ ∧ ∃ x : Vec K, Corner x ∧
      ∀ v : Vec K, (∀ i, x i ≤ v i) → ∀ i, pvals scale v i ≤ p (σ i) := by
  have pos (i) : 0 < p i := by
    apply Rat.lt_of_le_of_ne (hp i).1
    intro h
    apply miss
    refine ⟨1,by decide,hk, List.countP_pos_iff.mpr ⟨i,List.mem_finRange _,?_⟩⟩
    apply decide_eq_true
    rw [← h,Rat.mul_zero]
    simpa using Rat.le_of_lt hb
  let u := fun i => 1 / (scale*p i)
  have up (i) : 0 < scale*p i := Rat.mul_pos hs (pos i)
  have un (i) : 0 ≤ u i := Rat.le_of_lt ((Rat.lt_div_iff (up i)).mpr (by grind))
  have um : ¬ SimesHit u := by
    rintro ⟨r,hr,hk',e⟩
    apply miss
    refine ⟨r,hr,hk',Nat.le_trans e (count_mono ?_)⟩
    intro i hi
    apply decide_eq_true
    have a := (price_iff hr).mp (of_decide_eq_true hi)
    have b := Rat.mul_le_mul_of_nonneg_right a (Rat.le_of_lt (up i))
    have c : u i * (scale*p i) = 1 := Rat.div_mul_cancel (Rat.ne_of_gt (up i))
    rw [Rat.one_mul,Rat.mul_assoc,c,Rat.mul_one] at b
    have := Rat.mul_le_mul_of_nonneg_right b (Rat.le_of_lt hb)
    rw [← eq]
    grind_linarith
  obtain ⟨σ,hσ,hc⟩ := sorted_corner un um
  refine ⟨σ,hσ,u ∘ σ,hc,?_⟩
  intro v hv i
  let m := max 1 (scale*v i)
  have hm : 0 < m := by unfold m; grind
  have a := Rat.mul_le_mul_of_nonneg_right (hv i) (Rat.le_of_lt (up (σ i)))
  have b := Rat.mul_le_mul_of_nonneg_right (show scale*v i ≤ m by unfold m; grind)
    (Rat.le_of_lt (pos (σ i)))
  have c : u (σ i) * (scale*p (σ i)) = 1 := Rat.div_mul_cancel (Rat.ne_of_gt (up _))
  rw [Function.comp_apply,c] at a
  exact Rat.not_lt.mp fun e => by
    have := (Rat.lt_div_iff hm).mp e
    grind_linarith

theorem activation {α g d : Q} (ha : 0 < α) (hl : α < 1) (hg : 0 < g) (hd : d < g) :
    ∃ a, α < a ∧ a ≤ 1 ∧ a*d ≤ α*g := by
  by_cases e : d ≤ α*g
  · exact ⟨1,hl,Rat.le_refl,by rw [Rat.one_mul]; exact e⟩
  have hp : 0 < d := by have := Rat.mul_pos ha hg; grind
  have u := Rat.mul_lt_mul_of_pos_left hd ha
  exact ⟨α*g/d,(Rat.lt_div_iff hp).mpr u,
    Rat.le_of_lt ((Rat.div_lt_iff hp).mpr (by grind)),
    by rw [Rat.div_mul_cancel (Rat.ne_of_gt hp)]; exact Rat.le_refl⟩

theorem rot_inj (j : Fin K) : Injective (rotate j) := by
  intro i k e
  simp only [rotate,Fin.mk.injEq] at e
  split at e <;> split at e <;> omega

theorem rot_cost (v : Vec K) (i : Fin K) :
    sum (fun j => v (rotate j i)) = sum v := by
  have e := total_perm (rotate_perm i) v
  have comm (j) : rotate j i = rotate i j := by simp [rotate,Nat.add_comm]
  simp only [total,List.map_map,Function.comp_def] at e
  simp only [comm]
  exact e

theorem symmetric_admissibility {g : Q} (hk : 0 < K) (hg : 0 < g)
    (strict : StrictEnlargement K g) : Admissible K g := by
  intro F sym inc test dom α ha hl p hp improved
  apply Classical.byContradiction
  intro miss
  let scale := (K : Q)/(α*g)
  have hb := Rat.mul_pos ha hg
  have hs : 0 < scale := (Rat.lt_div_iff hb).mpr (by rw [Rat.zero_mul]; exact Rat.natCast_pos.mpr hk)
  have eq : scale*(α*g) = (K : Q) := Rat.div_mul_cancel (Rat.ne_of_gt hb)
  obtain ⟨σ,inj,x,hx,le⟩ := reciprocal_corner hk hs hb eq hp miss
  obtain ⟨t,ht,hf,hc⟩ := strict x hx
  obtain ⟨a,hα,h1,limit⟩ := activation ha hl hg hc
  have budget (i : Fin K) : a*scale*sum (fun j => val t (rotate j i)) ≤ (K : Q) := by
    rw [rot_cost]
    have := Rat.mul_le_mul_of_nonneg_left limit (Rat.le_of_lt hs)
    unfold cost at this
    grind_linarith
  have win (j : Fin K) : Forces (fun v => F (pvals scale v ∘ rotate j) ≤ α) t zero := by
    apply forces_imp _ hf
    intro v hv
    rw [sym _ (pv_cube scale v) _ (rot_inj j)]
    rcases hv with h|h
    · exact dom α ha hl _ (pv_cube _ _) (pv_hit hs eq h)
    · have e := inc _ (p ∘ σ) (pv_cube _ _) (fun i => hp (σ i)) (le v h)
      rw [sym _ hp _ inj] at e
      exact Rat.le_trans e improved
  exact Rat.not_le.mpr hα (test t a scale α ht (by grind) h1 hs ha hl budget win)


open Tree

def scaleTree (d : Q) : Tree K → Tree K
  | leaf i y => leaf i (d*y)
  | branch p a b => branch p (scaleTree d a) (scaleTree d b)

theorem valid_scale {d : Q} (hd : 0 ≤ d) {t : Tree K} (ht : validTree t) :
    validTree (scaleTree d t) := by
  induction t with
  | leaf => exact Rat.mul_nonneg hd ht
  | branch _ _ _ ih jh => exact ⟨ht.1,ht.2.1,ih ht.2.2.1,jh ht.2.2.2⟩

theorem scale_val (d : Q) (t : Tree K) : val (scaleTree d t) = fun i => d*val t i := by
  induction t with
  | leaf => funext; simp only [scaleTree,val,axis]; split <;> grind
  | branch _ _ _ ih jh => funext; simp only [scaleTree,val,ih,jh,mix]; grind

theorem scale_forces {d : Q} (hd : 0 ≤ d) {t : Tree K} {v : Vec K}
    (h : Forces (fun w => SimesHit (fun i => d*w i)) t v) :
    forcesSimes (scaleTree d t) (fun i => d*v i) := by
  have eq (a : Tree K) (v : Vec K) :
      join (fun i => d*v i) (val (scaleTree d a)) = fun i => d*join v (val a) i := by
    rw [scale_val]
    funext i
    unfold join
    rcases (Rat.le_total : v i ≤ val a i ∨ val a i ≤ v i) with e|e <;>
      have := Rat.mul_le_mul_of_nonneg_left e hd <;> grind
  induction t generalizing v with
  | leaf i y =>
    change SimesHit (join _ (val (scaleTree d (leaf i y))))
    rw [eq]; exact h
  | branch p a b ih jh =>
    have e := eq (branch p a b) v
    have l := ih h.1
    have r := jh h.2
    rw [← e] at l r
    exact ⟨l,r⟩

theorem normalized_hit {g α s d : Q} (hk : 0 < K) (h1 : α*g < 1)
    (de : d*(K : Q) = s*(α*g)) {v : Vec K} (h : Reject g α (pvals s v)) :
    SimesHit (fun i => d*v i) := by
  obtain ⟨r,hr,hk',e⟩ := h
  refine ⟨r,hr,hk',Nat.le_trans e (count_mono ?_)⟩
  intro i hi
  apply decide_eq_true
  apply (price_iff hr).mpr
  let m := max 1 (s*v i)
  have hm : 0 < m := by unfold m; grind
  have inv : pvals s v i*m = 1 := Rat.div_mul_cancel (Rat.ne_of_gt hm)
  have hle := Rat.mul_le_mul_of_nonneg_right (of_decide_eq_true hi) (Rat.le_of_lt hm)
  rw [Rat.mul_assoc,inv,Rat.mul_one] at hle
  have hlt := Rat.mul_lt_mul_of_pos_left h1 (Rat.natCast_pos.mpr hr)
  have cnt := Rat.natCast_le_natCast.mpr hk'
  have me : m = s*v i := by
    by_cases b : m = 1
    · rw [b,Rat.mul_one] at hle; grind
    unfold m at *
    grind
  rw [me] at hle
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr hk)
  rw [Rat.one_mul,show (r : Q)*(d*v i)*K = (r : Q)*(d*K)*v i by grind,de]
  grind_linarith

theorem corrected_valid {g : Q} {R : Rule K} (hk : 0 < K) (hg : 0 < g) (h1 : g ≤ 1)
    (hr : Valid R start unitBudget g) : Passes (Reject (K := K) g) := by
  intro t a s α ht ha _ hs hα hl budget success
  have k := Rat.natCast_pos.mpr hk
  let d := s*(α*g)/(K : Q)
  have hb := Rat.mul_pos hα hg
  have hd : 0 < d := (Rat.lt_div_iff k).mpr (by rw [Rat.zero_mul]; exact Rat.mul_pos hs hb)
  have hlt : α*g < 1 := by have := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt hα); grind
  have de : d*(K : Q) = s*(α*g) := Rat.div_mul_cancel (Rat.ne_of_gt k)
  let i : Fin K := ⟨0,hk⟩
  have ident : rotate i = id := by
    funext j
    apply Fin.ext
    simp [rotate,i,j.isLt]
  have win := success i
  rw [ident] at win
  have ww := scale_forces (Rat.le_of_lt hd)
    (forces_imp (fun v h => normalized_hit hk hlt de (v := v) h) win)
  have z : (fun i : Fin K => d*zero i) = zero := by funext; simp [zero]
  rw [z] at ww
  have lower := weak_duality_finite (valid_scale (Rat.le_of_lt hd) ht) ww hr
  rw [scale_val, sum, total_mul] at lower
  have b := budget i
  rw [rot_cost,sum] at b
  let C := total (List.finRange K) (val t)
  have lower' := Rat.mul_le_mul_of_nonneg_right lower (Rat.le_of_lt k)
  change g*K ≤ d*C*K at lower'
  rw [show d*C*K = d*K*C by grind,de] at lower'
  have e := Rat.mul_le_mul_of_nonneg_left lower' ha
  have f := Rat.mul_le_mul_of_nonneg_right b (Rat.le_of_lt hb)
  apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos hg k)
  unfold C at e
  grind_linarith

def Sharp (K : Nat) (g : Q) := Passes (Reject (K := K) g) ∧ Admissible K g

theorem sharp_of_exact {n : Nat} {t : Tree (n+1)} {R : Rule (n+1)} {g κ π : Q}
    (e : Exact t R g κ π) (h : g ≤ 1) : Sharp (n+1) g :=
  ⟨corrected_valid (by omega) e.positive h e.dual,
    symmetric_admissibility (by omega) e.positive e.admissible⟩

end Merger
end Simes
