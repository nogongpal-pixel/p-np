import PNP.PureSharpPair
import PNP.PureArityPotential
import PNP.PureWindowLooseLog

/-!
# Charging inversions along the diagonal

Increasing the column first turns a diagonal one into a zero.
Increasing the time restores a one for the following step.
The last drop uses a legal column just outside the square.
-/

namespace PNP.Pure.Tape.TraceBound.Sharp.Scan

open Window.Loose

variable {n r i j : Nat} {p : Program (Pin n)}

def ramp (i : Nat) := value (solid i true)
def point (n i j : Nat) := request n 2 (push (ramp i) true) (ramp j)

theorem ramp_bit (i k : Nat) : dig (ramp i) k = true ↔ k < i := by
  unfold ramp
  rw [dig_value]
  constructor
  · intro hit
    exact Nat.lt_of_not_ge fun le => by
      unfold Lift.stream at hit
      rw [dite_eq_right (Nat.not_lt_of_ge le)] at hit
      exact Bool.false_ne_true hit
  · exact fun lt => Lift.in_word _ lt

theorem ramp_step (i : Nat) : ramp (i+1) ≠ ramp i := by
  intro eq
  have high := (ramp_bit (i+1) i).mpr (Nat.lt_succ_self _)
  rw [eq] at high
  exact Nat.lt_irrefl _ ((ramp_bit i i).mp high)

theorem ramp_mono (i k : Nat) (h : dig (ramp i) k = true) :
    dig (ramp (i+1)) k = true :=
  (ramp_bit (i+1) k).mpr (Nat.lt_succ_of_lt ((ramp_bit i k).mp h))

theorem point_i (n i : Nat) : Sub (point n i i) (point n i (i+1)) := by
  intro a hit
  unfold point request address at *
  if col : a.1.val = 2 then
    rw [ite_eq_left col] at hit
    rw [ite_eq_left col]
    exact ramp_mono i _ hit
  else
    rw [ite_eq_right col] at hit
    rw [ite_eq_right col]
    exact hit

theorem point_t (n i : Nat) : Sub (point n i (i+1)) (point n (i+1) (i+1)) := by
  intro a hit
  unfold point request address at *
  if col : a.1.val = 2 then
    rw [ite_eq_left col] at hit
    rw [ite_eq_left col]
    exact hit
  else
    rw [ite_eq_right col] at hit
    rw [ite_eq_right col]
    if tim : a.1.val = 1 then
      rw [tim] at hit
      rw [tim]
      change dig (push (ramp i) true) a.2.val = true at hit
      change dig (push (ramp (i+1)) true) a.2.val = true
      cases h : a.2.val with
      | zero => exact dig_push_zero _ _
      | succ j =>
        rw [h,dig_push_next] at hit
        rw [dig_push_next]
        exact ramp_mono _ _ hit
    else
      rw [off_time (u := push (ramp i) true) tim]
      exact hit

theorem ramp_range (le : i ≤ j) : ramp i < 2^j :=
  Nat.lt_of_lt_of_le (value_lt _) (Nat.pow_le_pow_right (Nat.zero_lt_succ _) le)

theorem point_rank (width : r < n) (test : Square p r) (early : i ≤ r) :
    rank p (point n i i) < rank p (point n i (i+1)) := by
  have bound := ramp_range (Nat.le_trans (Nat.succ_le_succ early) width)
  have current := ramp_range early
  have col := Nat.le_of_lt (ramp_range (Nat.le_trans early (Nat.le_of_lt width)))
  have yes := (test _ _ current col).mpr rfl
  have no := fun e => ramp_step i ((test _ _ current (Nat.le_of_lt bound)).mp e)
  exact Arity.strict_rank p (point_i n i) yes no

theorem rank_at (width : r < n) (test : Square p r) (early : i ≤ r) :
    i ≤ rank p (point n i i) := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have prev := Nat.le_of_succ_le early
    exact Nat.le_trans (Nat.succ_le_succ (ih prev))
      (Nat.le_trans (point_rank width test prev) (rank_increasing p (point_t n i)))

theorem inversion_count (width : r < n) (test : Square p r) :
    lg r + 1 ≤ p.negs := by
  have le := Nat.succ_le_succ (rank_at width test (Nat.le_refl _))
  have lt := Nat.lt_of_le_of_lt
    (Nat.le_trans le (point_rank width test (Nat.le_refl _))) (rank_bound p _)
  apply Nat.lt_of_not_ge
  intro low
  exact Nat.not_le_of_lt lt (Nat.le_trans
    (Nat.pow_le_pow_right (Nat.zero_lt_succ _) low) (lg_bounds r).1)

end PNP.Pure.Tape.TraceBound.Sharp.Scan

#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.ramp_bit
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.ramp_step
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.ramp_mono
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.point_i
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.point_t
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.ramp_range
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.point_rank
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.rank_at
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.inversion_count
