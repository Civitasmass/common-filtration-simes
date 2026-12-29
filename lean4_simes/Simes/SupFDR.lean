import Simes.Rat

namespace Simes.FDP

/-- Two true labels and one false. x,y count arrivals at 1/3,1/2,1. -/
def risk (x y : Nat) : Q :=
  if x ≥ 3 ∨ y ≥ 3 ∨ (x ≥ 2 ∧ y ≥ 2) then 1
  else if x ≥ 1 ∧ y ≥ 1 then 2/3
  else if x ≥ 2 ∨ y ≥ 2 then 1/2 else 0

inductive Fan where
  | stop
  | pulse (i : Nat) (first : Bool) (left right : Fan)
open Fan

/-- Stop at unit risk. Symmetry identifies the two initial letters. -/
def fan := pulse 0 true
  (pulse 1 true (pulse 2 true stop stop)
    (pulse 3 false (pulse 4 true stop stop) (pulse 5 false stop stop)))
  (pulse 6 false
    (pulse 7 true (pulse 8 true stop stop) (pulse 9 false stop stop))
    (pulse 10 false (pulse 11 true stop stop) (pulse 12 false stop stop)))

abbrev Table := Nat → Q

def hedge (w : Table) : Fan → Nat → Nat → Q → Q → Q → Bool
  | stop, _, _, _, _, _ => true
  | pulse i k l r, x, y, c, a, b =>
    let u := if k then x+1 else x
    let v := if k then y else y+1
    let p := price (3 - (if k then x else y))
    let d := c+p*w i
    let A := if k then a-w i else a
    let B := if k then b else b-w i
    decide (0 ≤ w i ∧ 0 ≤ A ∧ 0 ≤ B ∧ risk u v ≤ d) &&
      hedge w l u v d A B && hedge w r u v d A B

def Feasible (c b : Q) := 0 ≤ c ∧ 0 ≤ b ∧ ∃ w, hedge w fan 0 0 c b b = true

structure Stats where
  mass : Q
  pay : Q
  X : Q
  Y : Q

/-- Unnormalized mass, reward and the two optimal stopped displays.
    m i is the mass ending at this prefix, not the through-mass. -/
def stats (m : Table) : Fan → Nat → Nat → Stats
  | stop, _, _ => ⟨0,0,0,0⟩
  | pulse i k l r, x, y =>
    let u := if k then x+1 else x
    let v := if k then y else y+1
    let L := stats m l u v
    let R := stats m r u v
    let M := m i+L.mass+R.mass
    let X := L.X+R.X
    let Y := L.Y+R.Y
    ⟨M, risk u v*m i+L.pay+R.pay,
      if k then max (price (3-x)*M) X else X,
      if k then Y else max (price (3-y)*M) Y⟩

def nonneg (m : Table) : Fan → Bool
  | stop => true
  | pulse i _ l r => decide (0 ≤ m i) && nonneg m l && nonneg m r

theorem one_purchase {p c a b z h t M N F H x y u v : Q}
    (hz : 0 ≤ z) (ha : 0 ≤ a-z) (ht : 0 ≤ t) (hh : h ≤ c+p*z)
    (left : F ≤ (c+p*z)*M+(a-z)*x+b*y)
    (right : H ≤ (c+p*z)*N+(a-z)*u+b*v) :
    h*t+F+H ≤ c*(t+M+N) + a*max (p*(t+M+N)) (x+u) + b*(y+v) := by
  let S := max (p*(t+M+N)) (x+u)
  have h1 := Rat.mul_le_mul_of_nonneg_right hh ht
  have h2 := Rat.mul_le_mul_of_nonneg_left (show p*(t+M+N) ≤ S by unfold S; grind) hz
  have h3 := Rat.mul_le_mul_of_nonneg_left (show x+u ≤ S by unfold S; grind) ha
  unfold S at *
  grind_linarith

theorem fdp_budget {m w : Table} {T : Fan} {x y : Nat} {c a b : Q}
    (hm : nonneg m T = true) (hw : hedge w T x y c a b = true) :
    let A := stats m T x y
    A.pay ≤ c*A.mass+a*A.X+b*A.Y := by
  induction T generalizing x y c a b with
  | stop => simp [stats,Rat.zero_add]
  | pulse i k l r il ir =>
    cases k <;> simp only [nonneg,hedge,stats,Bool.and_eq_true,decide_eq_true_eq,
      Bool.false_eq_true,↓reduceIte] at hm hw ⊢
    · have L := il hm.1.2 hw.1.2
      have R := ir hm.2 hw.2
      obtain ⟨hz,_,ha,hh⟩ := hw.1.1
      dsimp only at L R
      have swap (x y z : Q) : x+a*y+z = x+z+a*y := by grind
      rw [swap] at L R ⊢
      exact one_purchase hz ha hm.1.1 hh L R
    · exact one_purchase hw.1.1.1 hw.1.1.2.1 hm.1.1 hw.1.1.2.2.2
        (il hm.1.2 hw.1.2) (ir hm.2 hw.2)

def line (c b q : Q) := c + (2/3)*q*b

def knot (m : Table) (q r : Q) :=
  let A := stats m fan 0 0
  nonneg m fan && decide (A.mass = 1 ∧ A.pay = r ∧ A.X+A.Y = (2/3)*q)

theorem endpoint {m : Table} {c b q r : Q} (hk : knot m q r = true) (hf : Feasible c b) :
    r ≤ line c b q := by
  obtain ⟨_,_,w,hw⟩ := hf
  simp only [knot,Bool.and_eq_true,decide_eq_true_eq] at hk
  have a := fdp_budget hk.1 hw
  dsimp only at a
  rw [hk.2.1,hk.2.2.1, Rat.mul_one, Rat.add_assoc, ← Rat.mul_add,hk.2.2.2] at a
  unfold line
  rw [Rat.mul_comm _ b]
  exact a

def Segment (lo hi c b : Q) := Feasible c b ∧
  ∀ q, lo ≤ q → q ≤ hi → ∀ d e, Feasible d e → line c b q ≤ line d e q

theorem interpolate {lo hi c b : Q} (hf : Feasible c b)
    (hl : ∀ d e, Feasible d e → line c b lo ≤ line d e lo)
    (hh : ∀ d e, Feasible d e → line c b hi ≤ line d e hi) :
    Segment lo hi c b := by
  refine ⟨hf,?_⟩
  intro q hq hu d e he
  have a := hl d e he
  have z := hh d e he
  have p : (0 : Q) ≤ 2/3 := by decide +kernel
  unfold line at *
  rcases (Rat.le_total : b ≤ e ∨ e ≤ b) with u|u
  · have := Rat.mul_nonneg p (Rat.mul_nonneg (show 0 ≤ q-lo by grind) (show 0 ≤ e-b by grind))
    grind_linarith
  · have := Rat.mul_nonneg p (Rat.mul_nonneg (show 0 ≤ hi-q by grind) (show 0 ≤ b-e by grind))
    grind_linarith


def table (den : Q) (entries : List Q) : Table := fun i => entries[i]?.getD 0 / den

def m1 := table 9  [0,3,3,0,0,0,1,0,0,0,1,0,1]
def m2 := table 9  [0,0,3,1,0,2,1,0,0,0,1,0,1]
def m3 := table 12 [0,0,3,1,0,2,2,0,0,0,0,2,2]
def m4 := table 24 [0,0,3,0,3,6,4,0,0,0,0,4,4]
def m5 := table 9  [0,0,0,0,0,0,1,0,2,2,0,2,2]

def w1 := table 72 [45,42,36,108,0,15,99,48,0,0,0,48,24]
def w2 := table 72 [32,16,36,36,24,48,60,48,0,0,0,48,24]
def w3 := table 72 [24,16,32,24,24,48,48,48,0,0,0,48,24]
def w4 := table 72 [12,12,24,0,24,48,18,24,12,24,12,36,18]
def w5 := table 72 [0,16,16,0,16,32,0,16,16,32,16,32,16]

theorem endpoint_laws :
    knot m1 (2/3) (41/54) = true ∧ knot m2 (5/6) (8/9) = true ∧
    knot m3 (7/8) (11/12) = true ∧ knot m4 (15/16) (17/18) = true ∧
    knot m5 1 (26/27) = true := by decide +kernel

theorem piece_of_knots {lo hi c b : Q} (w m m' : Table)
    (hw : 0 ≤ c ∧ 0 ≤ b ∧ hedge w fan 0 0 c b b = true)
    (a : knot m lo (line c b lo) = true) (z : knot m' hi (line c b hi) = true) :
    Segment lo hi c b :=
  interpolate ⟨hw.1,hw.2.1,w,hw.2.2⟩ (fun _ _ h => endpoint a h) (fun _ _ h => endpoint z h)

theorem supfdr_five_pieces :
    Segment 0 (2/3) 0 (41/24) ∧
    Segment (2/3) (5/6) (13/54) (7/6) ∧
    Segment (5/6) (7/8) (1/3) 1 ∧
    Segment (7/8) (15/16) (19/36) (2/3) ∧
    Segment (15/16) 1 (2/3) (4/9) := by
  refine ⟨?_,piece_of_knots w2 m1 m2 (by decide +kernel) (by decide +kernel) (by decide +kernel),
    piece_of_knots w3 m2 m3 (by decide +kernel) (by decide +kernel) (by decide +kernel),
    piece_of_knots w4 m3 m4 (by decide +kernel) (by decide +kernel) (by decide +kernel),
    piece_of_knots w5 m4 m5 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  apply interpolate
  · exact ⟨by decide, by decide +kernel, w1, by decide +kernel⟩
  · intro c b h
    have := h.1
    simp only [line,Rat.mul_zero,Rat.zero_mul,Rat.add_zero]
    exact this
  · exact fun _ _ h => endpoint (m := m1) (by decide +kernel) h

end Simes.FDP
