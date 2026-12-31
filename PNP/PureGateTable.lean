import PNP.PureGatePlan

/-! Rectangular records for finite instruction lists. -/

namespace PNP.Pure.Tape.TraceBound.Gate

theorem offset_cancel (n m : Nat) : n + m - n = m := by
  induction n with
  | zero => rw [Nat.zero_add, Nat.sub_zero]
  | succ n ih => rw [Nat.succ_add, Nat.succ_sub_succ_eq_sub, ih]

def flatten (f : Nat → Bits) (w : Nat) : Nat → Bits
  | 0 => fun _ => false
  | h+1 => fun q => if q < h*w then flatten f w h q else f h (q - h*w)

theorem flatten_get (f : Nat → Bits) {w h i j : Nat} (a : i < h) (b : j < w) :
    flatten f w h (i*w+j) = f i j := by
  induction h with
  | zero => exact (Nat.not_lt_zero _ a).elim
  | succ h ih =>
    change (if i*w+j < h*w then flatten f w h (i*w+j) else f h (i*w+j - h*w)) = _
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ a) with
    | inl e => rw [ite_eq_left (cell_lt e b), ih e]
    | inr e => rw [e, ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right _ _)), offset_cancel]

def entry (u : Ins) : Nat → Bool → Bool
  | 0, b => u.code b
  | j+1, b => if j = u.src b then true else false

def laneEntry (u : Ins) (j l : Nat) := entry u j (if l = 0 then false else true)

theorem laneEntry_get (u : Ins) (j : Nat) (b : Bool) : laneEntry u j (lane b) = entry u j b := by
  cases b <;> rfl

def table (n s : Nat) (P : Plan) : Bits :=
  flatten (fun i => flatten (laneEntry (P i)) 2 (rowSpan n s)) (stride n s) (s+1)

variable {n s i j : Nat}

theorem table_get (P : Plan) (a : i ≤ s) (b : Bool) (k : Nat) (c : k < rowSpan n s) :
    table n s P (i*stride n s + (k*2 + lane b)) = entry (P i) k b := by
  have inner : k*2 + lane b < stride n s := cell_lt c (lane_lt b)
  unfold table
  rw [flatten_get _ (Nat.lt_succ_of_le a) inner, flatten_get _ c (lane_lt b), laneEntry_get]

theorem table_tag (P : Plan) (n : Nat) (a : i ≤ s) (b : Bool) :
    table n s P (tag n s i b) = (P i).code b := by
  have t := table_get P a b 0 (Nat.zero_lt_succ (outOff n s))
  rw [Nat.zero_mul, Nat.zero_add] at t
  exact t

theorem table_mark (P : Plan) (a : i ≤ s) (b : Bool) (c : j < slot n i) :
    table n s P (mark n s i b j) = (if j = (P i).src b then true else false) :=
  table_get P a b (j+1) (Nat.lt_of_le_of_lt c (slot_bound n a))

theorem Fits.stamped {P : Plan} (h : Fits n s P) : Stamped n s (table n s P) P := by
  intro i e b
  have lt := (h i e).bound b
  refine ⟨⟨⟨lt, ?_⟩, ?_⟩, table_tag P n e b⟩
  · rw [table_mark P e b lt, ite_eq_left rfl]
  · intro j f
    cases Nat.decEq j ((P i).src b) with
    | isTrue g => exact g
    | isFalse g =>
      have k := f.2
      rw [table_mark P e b f.1, ite_eq_right g] at k
      exact (Bool.false_ne_true k).elim

end PNP.Pure.Tape.TraceBound.Gate

#print axioms PNP.Pure.Tape.TraceBound.Gate.offset_cancel
#print axioms PNP.Pure.Tape.TraceBound.Gate.flatten_get
#print axioms PNP.Pure.Tape.TraceBound.Gate.laneEntry_get
#print axioms PNP.Pure.Tape.TraceBound.Gate.table_get
#print axioms PNP.Pure.Tape.TraceBound.Gate.table_tag
#print axioms PNP.Pure.Tape.TraceBound.Gate.table_mark
#print axioms PNP.Pure.Tape.TraceBound.Gate.Fits.stamped
