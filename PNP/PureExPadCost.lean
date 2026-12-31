import PNP.PurePadRounds

/-!
# A uniform quadratic charge

The unit price covers a pair of visits or one input visit and a reset.
Each input letter is charged once. A doubling with w old padding cells
charges one additional unit per new cell, hence exactly w additional
units. The bound does not use the group length or the simulated machine.
-/

namespace PNP.Pure.Tape.Pad.ExPad

open PNP.Pure.Tape.Pad.Prefix

def price (m : Nat) := tour m + (tour m + closeTime m)

def budget (m : Nat) := 1 + tour m + (price m * m + tour m)

theorem price_poly : Poly price := tour_poly.add (tour_poly.add close_poly)

theorem budget_poly : Poly budget :=
  ((Poly.constant 1).add tour_poly).add ((price_poly.mul .variableN).add tour_poly)

variable {i j m n w : Nat}

theorem close_mono (le : i ≤ j) : closeTime i ≤ closeTime j :=
  Nat.add_le_add (Nat.succ_le_succ le)
    (Nat.add_le_add_left (Nat.mul_le_mul_left 2 le) 1)

theorem single_cost (le : i ≤ m) : tour i ≤ price m :=
  Nat.le_trans (tour_mono le) (Nat.le_add_right _ _)

theorem pair_cost (hi : i ≤ m) (hj : j ≤ m) : tour i + tour j ≤ price m :=
  Nat.add_le_add (tour_mono hi) (Nat.le_trans (tour_mono hj) (Nat.le_add_right _ _))

theorem double_cost (hi : i ≤ m) (hj : j ≤ m) :
    tour i + (price m * w + closeTime j) ≤ price m * (w+1) := by
  rw [Nat.add_left_comm]
  exact Nat.add_le_add_left
    (Nat.le_trans (Nat.add_le_add (tour_mono hi) (close_mono hj)) (Nat.le_add_left _ _)) _

theorem price_next (m i w : Nat) :
    price m * (i+w) + price m = price m * (i+1+w) :=
  congrArg (fun a => price m * a) (Nat.add_right_comm i w 1)

theorem price_double (m i w : Nat) :
    price m * (i+w) + price m * (w+1) = price m * (i+1+(w+w)) := by
  rw [← Nat.mul_add,← Nat.add_assoc,Nat.add_assoc i w w,Nat.add_right_comm i (w+w) 1]

theorem tour_eq (m : Nat) : tour m = (m+1)*2 := (Nat.mul_two _).symm

theorem reset_le (m : Nat) : resetTime m ≤ tour m := by
  unfold resetTime
  rw [Nat.two_mul,← Nat.add_assoc,Nat.add_comm 1 m]
  exact Nat.add_le_add_left (Nat.le_succ m) (m+1)

theorem close_le (m : Nat) : closeTime m ≤ (m+1)*3 := by
  unfold closeTime
  rw [Nat.add_comm (m+1)]
  exact Nat.add_le_add_right (Nat.le_trans (reset_le m) (Nat.le_of_eq (tour_eq m))) _

theorem price_le (m : Nat) : price m ≤ (m+1)*7 := by
  have tourBound := Nat.le_of_eq (tour_eq m)
  have total := Nat.add_le_add tourBound (Nat.add_le_add tourBound (close_le m))
  rw [← Nat.mul_add,← Nat.mul_add] at total
  exact total

theorem square_eq (m : Nat) : m^2 = m*m := congrArg (fun k => k*m) (Nat.one_mul m)

theorem quadratic (m : Nat) : budget m ≤ 7*(m+1)^2 := by
  have first : 1 + tour m ≤ (m+1)*3 := by
    rw [Nat.add_comm,tour_eq]
    exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le m)) _
  have ends := Nat.add_le_add first (Nat.le_of_eq (tour_eq m))
  rw [← Nat.mul_add] at ends
  have short : 1 + tour m + tour m ≤ (m+1)*7 :=
    Nat.le_trans ends (Nat.mul_le_mul_left _ (by decide))
  unfold budget
  rw [Nat.add_left_comm,square_eq,← reassociate,Nat.mul_comm 7 (m+1),Nat.mul_succ ((m+1)*7) m]
  exact Nat.add_le_add (Nat.mul_le_mul_right m (price_le m)) short

end PNP.Pure.Tape.Pad.ExPad

#print axioms PNP.Pure.Tape.Pad.ExPad.price_poly
#print axioms PNP.Pure.Tape.Pad.ExPad.budget_poly
#print axioms PNP.Pure.Tape.Pad.ExPad.close_mono
#print axioms PNP.Pure.Tape.Pad.ExPad.single_cost
#print axioms PNP.Pure.Tape.Pad.ExPad.pair_cost
#print axioms PNP.Pure.Tape.Pad.ExPad.double_cost
#print axioms PNP.Pure.Tape.Pad.ExPad.price_next
#print axioms PNP.Pure.Tape.Pad.ExPad.price_double
#print axioms PNP.Pure.Tape.Pad.ExPad.tour_eq
#print axioms PNP.Pure.Tape.Pad.ExPad.reset_le
#print axioms PNP.Pure.Tape.Pad.ExPad.close_le
#print axioms PNP.Pure.Tape.Pad.ExPad.price_le
#print axioms PNP.Pure.Tape.Pad.ExPad.square_eq
#print axioms PNP.Pure.Tape.Pad.ExPad.quadratic
