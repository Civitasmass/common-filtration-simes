import Simes.Game

/-!
A sufficient certificate for sharing continuation rules. Each node asks for
a vector of budgets B/C per unit of outstanding payoff. An edge retains
u/(u+e) of the deficit and pays e/(u+e) at the arriving quote. Its child
may reorder labels. Every comparison in the table is on natural numbers.
-/
namespace Simes.Compression

variable {K : Nat}

structure Node (K : Nat) where
  d : Profile K
  B : Profile K
  C : Nat

structure Rename (K : Nat) where
  f : Fin K → Fin K
  inj : ∀ i j, f i = f j → i = j

def Funds (x : Node K) (ρ : Fin K → Fin K) (b : Vec K) (g : Q) :=
  ∀ j, g*(x.B (ρ j) : Q) ≤ b j*(x.C : Q)

/-- The same table node can be used at any scale or in any labeling. -/
def Good (x : Node K) :=
  0 < x.C ∧ ∀ (ρ : Fin K → Fin K) (b : Vec K) (g : Q),
    Injective ρ → (∀ i, 0 ≤ b i) → 0 ≤ g → Funds x ρ b g →
    ∃ R : Rule K, Valid R (x.d ∘ ρ) b g

abbrev Cert (K : Nat) := {x : Node K // Good x}
structure Edge (K : Nat) where
  u : Nat
  e : Nat
  perm : Rename K
  child : Cert K

def fits (x : Node K) (i : Fin K) (l : Edge K) : Bool :=
  let r := x.d i - 1
  let y := l.child.val
  decide (0 < l.u + l.e) && (List.finRange K).all fun j =>
    decide (y.d (l.perm.f j) = advance x.d i j ∧
      x.C * (l.u * y.B (l.perm.f j) + (if j = i then l.e*r else 0)*y.C)
        ≤ (l.u+l.e) * x.B j * y.C)

def check (x : Node K) (edges : Fin K → Option (Edge K)) : Bool :=
  decide (0 < x.C) && liveTest x.d && (List.finRange K).all fun i =>
    decide (2 ≤ x.d i) &&
    match edges i with
    | none => decide ((x.d i - 1)*x.C ≤ x.B i)
    | some l => fits x i l

theorem scaled {a d u e r b k : Nat} {v t : Q}
    (ha : 0 < a) (ht : 0 ≤ t)
    (h : (t*((u : Q)+e))*(b : Q) ≤ v*(a : Q))
    (ok : a*(u*k + r*d) ≤ (u+e)*b*d) :
    (t*(u : Q))*(k : Q) ≤ (v-t*(r : Q))*(d : Q) := by
  have p := Rat.natCast_le_natCast.mpr ok
  simp only [Rat.natCast_mul, Rat.natCast_add] at p
  have g := Rat.mul_le_mul_of_nonneg_left p ht
  have f := Rat.mul_le_mul_of_nonneg_right h (Rat.natCast_nonneg (a := d))
  apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr ha)
  grind_linarith

theorem settle {a b r : Nat} {g v : Q} (ha : 0 < a) (hr : 0 < r) (hg : 0 ≤ g)
    (h : g*(b : Q) ≤ v*(a : Q)) (ok : r*a ≤ b) : g-price r*v ≤ 0 := by
  have u := Rat.natCast_le_natCast.mpr ok
  rw [Rat.natCast_mul] at u
  have := Rat.mul_le_mul_of_nonneg_left u hg
  have e : g*(r : Q) ≤ v := Rat.le_of_mul_le_mul_right (by grind_linarith) (Rat.natCast_pos.mpr ha)
  have eq : price r * (r : Q) = 1 := Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr hr))
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr hr)
  rw [Rat.zero_mul,show (g-price r*v)*(r : Q) = g*r-(price r*r)*v by grind, eq,Rat.one_mul]
  grind_linarith

theorem edge_sound {x : Node K} {ρ : Fin K → Fin K} {b : Vec K} {g : Q}
    {i : Fin K} {l : Edge K} (hx : 0 < x.C) (hi : Injective ρ)
    (hb : ∀ j, 0 ≤ b j) (hg : 0 ≤ g) (hf : Funds x ρ b g) (hr : 2 ≤ x.d (ρ i))
    (ok : fits x (ρ i) l = true) :
    ∃ z R, 0 ≤ z ∧ z ≤ b i ∧
      Valid R (advance (x.d ∘ ρ) i) (debit b i z) (g-quote (x.d ∘ ρ) i*z) := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  let r := x.d (ρ i)-1
  let t := g / ((l.u : Q)+l.e)
  let z := t * ((l.e*r : Nat) : Q)
  let y := l.child.val
  let σ := l.perm.f ∘ ρ
  have hd := Rat.natCast_pos.mpr ok.1
  rw [Rat.natCast_add] at hd
  have eq : t*((l.u : Q)+l.e) = g := Rat.div_mul_cancel (Rat.ne_of_gt hd)
  have ht : 0 ≤ t := Rat.le_of_mul_le_mul_right (by rw [eq,Rat.zero_mul]; exact hg) hd
  have hz : 0 ≤ z := Rat.mul_nonneg ht Rat.natCast_nonneg
  have ij (j) : ρ j = ρ i ↔ j = i := ⟨hi _ _,congrArg ρ⟩
  have fa : Funds y σ (debit b i z) (t*(l.u : Q)) := by
    intro j
    have e := hf j
    rw [← eq] at e
    have f := scaled hx ht e (ok.2 (ρ j) (List.mem_finRange _)).2
    simp only [ij] at f
    unfold debit
    split
    · rename_i hj
      rw [ite_eq_left hj] at f
      exact f
    · rename_i hj
      simp only [hj,↓reduceIte,Rat.natCast_ofNat,Rat.mul_zero] at f
      have h0 : b j - 0 = b j := by grind
      rw [h0] at f
      exact f
  have hn := Rat.mul_nonneg ht (Rat.natCast_nonneg (a := l.u))
  have cost := fa i
  simp only [debit,↓reduceIte] at cost
  have hle : z ≤ b i := by
    have a := Rat.le_trans (Rat.mul_nonneg hn (Rat.natCast_nonneg (a := y.B (σ i)))) cost
    have c : 0 ≤ b i - z := Rat.le_of_mul_le_mul_right
      (by rw [Rat.zero_mul]; exact a) (Rat.natCast_pos.mpr l.child.property.1)
    grind_linarith
  have inj : Injective σ := fun j k h => hi _ _ (l.perm.inj _ _ h)
  obtain ⟨R, hR⟩ := l.child.property.2 σ _ _ inj (fun j => (debit_bounds hb i hz hle j).1) hn fa
  have price_eq : quote (x.d ∘ ρ) i * (r : Q) = 1 :=
    Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr (show 0 < r by unfold r; omega)))
  have due : g-quote (x.d ∘ ρ) i*z = t*(l.u : Q) := by
    unfold z; rw [Rat.natCast_mul]; grind
  have prof : advance (x.d ∘ ρ) i = y.d ∘ σ := by
    funext j
    have e := (ok.2 (ρ j) (List.mem_finRange _)).1
    simp only [advance,ij] at e
    exact e.symm
  exact ⟨z,R,hz,hle,by rw [due,prof]; exact hR⟩

theorem check_sound {x : Node K} {edges : Fin K → Option (Edge K)}
    (h : check x edges = true) : Good x := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  refine ⟨h.1.1,?_⟩
  intro ρ b g hi hb hg hf
  have step (i : Fin K) : ∃ z R, 0 ≤ z ∧ z ≤ b i ∧
      Valid R (advance (x.d ∘ ρ) i) (debit b i z) (g-quote (x.d ∘ ρ) i*z) := by
    obtain ⟨hr,ok⟩ := h.2 (ρ i) (List.mem_finRange _)
    cases e : edges (ρ i) with
    | none =>
      rw [e] at ok
      exact ⟨b i,.paid,hb i,Rat.le_refl,
        settle h.1.1 (show 0 < x.d (ρ i)-1 by omega) hg (hf i) (of_decide_eq_true ok)⟩
    | some l =>
      rw [e] at ok
      exact edge_sound h.1.1 hi hb hg hf hr ok
  let w := fun i => Classical.choose (step i)
  let next := fun i => Classical.choose (Classical.choose_spec (step i))
  refine ⟨.row (fun i => some (w i)) next, ?_, fun i =>
    Classical.choose_spec (Classical.choose_spec (step i))⟩
  intro r hp hk
  exact Nat.lt_of_le_of_lt (count_embed ρ hi (fun _ e => e)) (liveTest_sound h.1.2 r hp hk)

def certify (x : Node K) (edges : Fin K → Option (Edge K))
    (ok : check x edges = true) : Cert K := ⟨x,check_sound ok⟩

def six {α : Type} (a b c d e f : α) (i : Fin 6) : α :=
  match i.val with
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f

end Simes.Compression
