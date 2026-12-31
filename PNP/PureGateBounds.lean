import PNP.PureGateRecord

/-! Bounds on the cells used by a record and a row. -/

namespace PNP.Pure.Tape.TraceBound.Gate

theorem cell_lt {i h j w : Nat} (a : i < h) (b : j < w) : i*w+j < h*w := by
  have bound : i*w+w ≤ h*w := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right w a
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left b _) bound

variable {n s i j : Nat}

theorem index_lt (p : Pin n) : index p < raw n := cell_lt p.1.isLt p.2.isLt

theorem raw_lt (n i : Nat) : raw n < slot n i :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 1)) (Nat.le_add_right _ _)

theorem one_lt (n i : Nat) : raw n + 1 < slot n i :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)

theorem slot_mono (n : Nat) (h : i ≤ j) : slot n i ≤ slot n j :=
  Nat.add_le_add_left h _

theorem slot_lt (n : Nat) (h : i < j) : slot n i < slot n j :=
  Nat.add_lt_add_left h _

theorem slot_bound (n : Nat) (h : i ≤ s) : slot n i < rowSpan n s :=
  Nat.lt_succ_of_le (slot_mono n h)

theorem input_bound (p : Pin n) (s : Nat) : index p < rowSpan n s :=
  Nat.lt_succ_of_lt (Nat.lt_trans (index_lt p) (raw_lt n s))

theorem prev_bound (a : i ≤ s) (b : j < slot n i) : j < rowSpan n s :=
  Nat.lt_trans b (slot_bound n a)

theorem lane_lt (b : Bool) : lane b < 2 := by
  cases b
  · exact Nat.zero_lt_succ 1
  · exact Nat.lt_succ_self 1

theorem tag_inner (n s : Nat) (b : Bool) : lane b < stride n s := by
  have h := cell_lt (Nat.zero_lt_succ (outOff n s)) (lane_lt b)
  rw [Nat.zero_mul, Nat.zero_add] at h
  exact h

theorem mark_inner (a : i ≤ s) (b : Bool) (c : j < slot n i) :
    (j+1)*2 + lane b < stride n s :=
  cell_lt (Nat.lt_of_le_of_lt c (slot_bound n a)) (lane_lt b)

theorem tag_lt (n : Nat) (a : i ≤ s) (b : Bool) : tag n s i b < tableSize n s :=
  cell_lt (Nat.lt_succ_of_le a) (tag_inner n s b)

theorem mark_lt (a : i ≤ s) (b : Bool) (c : j < slot n i) :
    mark n s i b j < tableSize n s :=
  cell_lt (Nat.lt_succ_of_le a) (mark_inner a b c)

theorem mark_ge (n s i : Nat) (b : Bool) (j : Nat) : j ≤ mark n s i b j := by
  have h : j ≤ (j+1)*2 := by
    rw [Nat.mul_succ, Nat.mul_one]
    exact Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _)
  exact Nat.le_trans (Nat.le_trans h (Nat.le_add_right _ _)) (Nat.le_add_left _ _)

end PNP.Pure.Tape.TraceBound.Gate

#print axioms PNP.Pure.Tape.TraceBound.Gate.cell_lt
#print axioms PNP.Pure.Tape.TraceBound.Gate.index_lt
#print axioms PNP.Pure.Tape.TraceBound.Gate.raw_lt
#print axioms PNP.Pure.Tape.TraceBound.Gate.one_lt
#print axioms PNP.Pure.Tape.TraceBound.Gate.slot_mono
#print axioms PNP.Pure.Tape.TraceBound.Gate.slot_lt
#print axioms PNP.Pure.Tape.TraceBound.Gate.slot_bound
#print axioms PNP.Pure.Tape.TraceBound.Gate.input_bound
#print axioms PNP.Pure.Tape.TraceBound.Gate.prev_bound
#print axioms PNP.Pure.Tape.TraceBound.Gate.lane_lt
#print axioms PNP.Pure.Tape.TraceBound.Gate.tag_inner
#print axioms PNP.Pure.Tape.TraceBound.Gate.mark_inner
#print axioms PNP.Pure.Tape.TraceBound.Gate.tag_lt
#print axioms PNP.Pure.Tape.TraceBound.Gate.mark_lt
#print axioms PNP.Pure.Tape.TraceBound.Gate.mark_ge
