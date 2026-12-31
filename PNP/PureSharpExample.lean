import PNP.PureSharpRanks

/-!
# An unconditional example at the two-axis threshold

Here lg b is the floor of log₂(b+1). For n positive,
width n = floor(log₂(2n)). Every positive accepting table of this
linear-time machine requires at least
2n + 4 + 2 width(n) + lg(width(n)) gates.
-/

namespace PNP.Pure.Tape.TraceBound.Sharp.Scan

open Universal Window.Loose

variable {n R r : Nat} {p : Program (Pin n)} {x : Word n}

def width (n : Nat) := lg (n+n).pred
def budget (n : Nat) := (n+n+3) + (width n + width n) + lg (width n)

theorem range_width (pos : 0 < n) :
    2^(width n) ≤ n+n ∧ n+n < 2^(width n+1) := by
  have h := lg_bounds (n+n).pred
  have eq : (n+n).pred + 1 = n+n := Nat.succ_pred_eq_of_pos (Nat.lt_add_right _ pos)
  rw [eq] at h
  exact h

theorem short (late : (n+n)*2+1 ≤ 2^n) (room : 2^r ≤ n+n) : r < n := by
  rw [Nat.mul_two] at late
  have less := Nat.lt_of_le_of_lt (Nat.le_trans room (Nat.le_add_right (n+n) _)) late
  exact Nat.lt_of_not_ge fun low =>
    Nat.not_le_of_lt less (Nat.pow_le_pow_right (Nat.zero_lt_succ _) low)

theorem lower (size : TableauProof.Fits machine (2^n) R n)
    (start : Starts (code machine R) x) (valid : Evidence x R (decode p))
    (big : 2 ≤ n) (late : (n+n)*2+1 ≤ 2^n) :
    (n+n+4) + (width n + width n) + lg (width n) ≤ p.size := by
  have pos : 0 < n := Nat.le_trans (by decide : 1 ≤ 2) big
  have room := (range_width pos).1
  have less := short late room
  have eq := square size start valid late room
  have raw := paid_support (Nat.le_of_lt less) pos (tests size start valid big) eq
  have neg := inversion_count less eq
  exact Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_left neg _) raw)

theorem lower_at (size : TableauProof.Fits machine (2^n) R n)
    (start : Starts (code machine R) x) (big : 2 ≤ n)
    (late : (n+n)*2+1 ≤ 2^n) : Lower machine R x (budget n) := by
  have yes := accepted (x := x) (Nat.le_trans (by decide : 1 ≤ 2) big) late
  refine ⟨yes,exact_evidence machine size start yes,?_⟩
  intro p valid
  have cost := lower size start valid big late
  rw [Nat.succ_add (n+n+3),Nat.succ_add (_ + (width n+width n))] at cost
  exact cost

theorem sweep_cone : PolyCone budget := by
  have poly : Poly (fun n => (n+n)*2+1) :=
    .add (.mul (.add .variableN .variableN) (.constant 2)) (.constant 1)
  obtain ⟨H,late⟩ := Balance.eventual poly
  refine ⟨Q,Origin.Pair,machine,5,headSize 5+(2+H),timely,legal,Nat.le_add_right _ _,?_⟩
  intro n hn x start
  have ok := Nat.le_trans (Nat.le_add_left _ _) hn
  have time := late n (Nat.le_trans (Nat.le_add_left _ _) ok)
  have len := Nat.le_trans (Nat.le_add_right (n+n) (n+n))
    (Nat.le_trans (Nat.le_of_eq (Nat.mul_two _).symm) (Nat.le_of_succ_le time))
  exact lower_at (fits_prefix legal len start) start
    (Nat.le_trans (Nat.le_add_right _ _) ok) time

end PNP.Pure.Tape.TraceBound.Sharp.Scan

#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.range_width
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.short
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.lower
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.lower_at
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.sweep_cone
