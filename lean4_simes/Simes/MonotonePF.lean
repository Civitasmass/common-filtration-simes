import Simes.Rat

namespace Simes.PF

def capped (x y : Q) := if x < 1 then min y 1 else x

theorem capped_increasing {x x' y y' : Q} (hx : x ≤ x') (hy : y ≤ y') :
    capped x y ≤ capped x' y' := by unfold capped; grind

def hold (c b x u y : Q) := c+b*x+u*(y-x)

theorem freeze_dominates (x y : Q) :
    capped x y ≤ hold 0 1 x (if x < 1 then 1 else 0) y := by
  unfold capped hold
  split <;> grind

/-- Necessary restrictions of an increasing portfolio to the four test rows. -/
def Grid (c b u v : Q) :=
  0 ≤ u ∧ u ≤ b ∧ 0 ≤ v ∧ v ≤ b ∧ 2 ≤ c+2*b ∧
  capped 1 0 ≤ hold c b 1 v 0 ∧
  capped (1/2) 1 ≤ hold c b (1/2) u 1 ∧
  hold c b (1/2) u 2 ≤ hold c b 1 v 2

theorem monotone_pf_obstruction {c b u v : Q} (h : Grid c b u v) : 6/5 ≤ c+b := by
  have a : capped 1 0 = 1 := by decide +kernel
  have d : capped (1/2) 1 = 1 := by decide +kernel
  unfold Grid hold at h
  rw [a,d] at h
  grind

theorem grid_tight : Grid (2/5) (4/5) (2/5) (1/5) ∧ (2/5 : Q)+4/5 = 6/5 := by
  unfold Grid
  decide +kernel

theorem monotone_pf_refutation {c b u v : Q} (h : Grid c b u v) (budget : c+b ≤ 1) :
    False := by
  have := monotone_pf_obstruction h
  grind

end Simes.PF
