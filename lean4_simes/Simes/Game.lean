import Simes.Dual

namespace Simes
open Tree Rule
variable {K : Nat}

def capital (b v : Vec K) := sum fun i => b i * v i

theorem capital_branch (b : Vec K) (p : Q) (a c : Tree K) :
    capital b (val (branch p a c)) = mix p (capital b (val a)) (capital b (val c)) := by
  unfold capital
  rw [← sum_mix]
  apply congrArg sum
  funext i
  simp only [val,mix]
  grind

theorem pay_le {v b : Vec K} {i : Fin K} {y z : Q} (hz : 0 ≤ z) (hy : y ≤ v i) :
    y*z + capital (debit b i z) v ≤ capital b v := by
  have h := Rat.mul_le_mul_of_nonneg_right hy hz
  unfold capital
  rw [sum_change _ (fun j => b j * v j) i (by intro j e; simp [debit,e])]
  simp only [debit, ↓reduceIte]
  grind

/-- All past grid crossings have been serialized, including ties. -/
def Caught (d : Profile K) (v : Vec K) :=
  ∀ i r, 0 < r → r ≤ K → price r ≤ v i → d i ≤ r

theorem not_hit {d : Profile K} {v : Vec K} (a : Live d) (e : Caught d v) :
    ¬ SimesHit v := by
  rintro ⟨r,hr,hk,b⟩
  apply Nat.not_le_of_lt (a r hr hk)
  exact Nat.le_trans b (count_mono fun i h =>
    decide_eq_true (e i r hr hk (of_decide_eq_true h)))

theorem caught_join {d : Profile K} {u v : Vec K} (a : Caught d u)
    (none : ¬ ∃ i, 2 ≤ d i ∧ quote d i ≤ v i) : Caught d (join u v) := by
  intro i r hr hk hv
  by_cases e : price r ≤ u i
  · exact a i r hr hk e
  have hi : price r ≤ v i := by unfold join at hv; grind
  apply Nat.le_of_not_lt
  intro h
  exact none ⟨i,by omega,Rat.le_trans (price_anti hr (by omega)) hi⟩

/-- Serialize as many crossings as are available at this node before
    conditioning on its children. The inner induction keeps the rule fixed. -/
theorem stopping_budget {R : Rule K} {d : Profile K} {b u : Vec K} {g : Q} {t : Tree K}
    (hR : Valid R d b g) (hb : ∀ i, 0 ≤ b i) (hu : Caught d u)
    (ht : validTree t) (hf : forcesSimes t u) : g ≤ capital b (val t) := by
  induction R generalizing t d b g u with
  | paid =>
    exact Rat.le_trans hR (total_nonneg fun i _ => Rat.mul_nonneg (hb i) (valid_nonneg ht i))
  | row w next ih =>
    have move (t : Tree K) (h : validTree t) (v : Vec K) (e : Caught d v)
        (f : forcesSimes t v) (cross : ∃ i, 2 ≤ d i ∧ quote d i ≤ val t i) :
        g ≤ capital b (val t) := by
      obtain ⟨i,_,hi⟩ := cross
      obtain ⟨hz,he,hc⟩ := hR.2 i
      have hnew : Caught (advance d i) v := by
        intro j r hp hk hq
        have := e j r hp hk hq
        unfold advance
        split <;> omega
      have limit := ih i hc (fun j => (debit_bounds hb i hz he j).1) hnew h f
      have budget := pay_le (b := b) hz hi
      grind_linarith
    induction t generalizing u with
    | leaf i y =>
      by_cases h : ∃ j, 2 ≤ d j ∧ quote d j ≤ val (leaf i y) j
      · exact move _ ht _ hu hf h
      exact False.elim (not_hit hR.1 (caught_join hu h) hf)
    | branch p a c left right =>
      by_cases h : ∃ j, 2 ≤ d j ∧ quote d j ≤ val (branch p a c) j
      · exact move _ ht _ hu hf h
      obtain ⟨hp,hq,ha,hc⟩ := ht
      have e := caught_join hu h
      rw [capital_branch]
      exact mix_le (Rat.le_of_lt hp) (Rat.le_of_lt hq) (left e ha hf.1) (right e hc hf.2)

theorem weak_duality_finite {t : Tree K} {R : Rule K} {g : Q}
    (ht : validTree t) (hf : forcesSimes t zero) (hr : Valid R start unitBudget g) :
    g ≤ sum (val t) := by
  have h : Caught (K := K) start zero := by
    intro i r hp _ e
    exact False.elim ((Rat.not_le.mpr (price_pos hp)) e)
  have e := stopping_budget hr (fun _ => show (0 : Q) ≤ 1 by decide) h ht hf
  simpa only [capital,unitBudget,Rat.one_mul] using e

end Simes
