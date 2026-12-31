import PNP.PureTraceTrial
import PNP.PureGateWrites

/-!
# Writing the entire challenge in one word

The finitely many rows are selected constructively. The extra cells
after the sheet and the rows do not affect the readout.
-/

namespace PNP.Pure.Tape.TraceBound.Trial

variable {M n s k total r : Nat} {p : Program (Pin n)} {T : Gate.Bits}

theorem select_rows (h : Gate.Presents n s T p) (req : Nat → Input (Pin n)) (k : Nat) :
    ∃ f : Nat → Gate.Bits, ∀ r, r < k →
      Gate.OnPins n (f r) (req r) ∧ Gate.Row n s T (f r) := by
  induction k with
  | zero => exact ⟨fun _ _ => false,fun r hr => (Nat.not_lt_zero r hr).elim⟩
  | succ k ih =>
    obtain ⟨f,earlier⟩ := ih
    obtain ⟨v,valid⟩ := h.1 (req k)
    refine ⟨fun r => if r = k then v else f r,?_⟩
    intro r hr
    change Gate.OnPins n (if r = k then v else f r) (req r) ∧
      Gate.Row n s T (if r = k then v else f r)
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hr) with
    | inl eq =>
      subst r
      rw [ite_eq_left (Eq.refl k)]
      exact valid
    | inr lt =>
      rw [ite_eq_right (Nat.ne_of_lt lt)]
      exact earlier r lt

def rowBits (n s : Nat) (f : Nat → Gate.Bits) : Gate.Bits :=
  fun i =>
    let pair := Universal.readDigit (Gate.outOff n s) i
    f pair.1 pair.2

theorem rowBits_at (f : Nat → Gate.Bits) (r : Nat) {i : Nat} (low : i < Gate.rowSpan n s) :
    rowBits n s f (r*Gate.rowSpan n s+i) = f r i := by
  change rowBits n s f (Universal.put (Gate.outOff n s) r i) = _
  unfold rowBits
  rw [Universal.read_put r (Nat.le_of_lt_succ low)]

def block (n s k : Nat) (f : Nat → Gate.Bits) :=
  append (Binary.sheet n) (Lift.takeWord (rowBits n s f) (k*Gate.rowSpan n s))

def repliesWord (n s k total : Nat) (f : Nat → Gate.Bits) :=
  Lift.takeWord (Lift.stream (block n s k f)) total

theorem block_at (u : Word M) (f : Nat → Gate.Bits)
    (room : Binary.span n + k * Gate.rowSpan n s ≤ total)
    {i : Nat} (low : i < Binary.span n + k * Gate.rowSpan n s) :
    Lift.stream (append u (repliesWord n s k total f)) (M+i) =
      Lift.stream (block n s k f) i :=
  have inside := Nat.lt_of_lt_of_le low room
  (Lift.stream_right u _ inside).trans (Lift.in_word (repliesWord n s k total f) inside)

theorem sheet_written (u : Word M) (f : Nat → Gate.Bits)
    (room : Binary.span n + k * Gate.rowSpan n s ≤ total) :
    Binary.Good (append u (repliesWord n s k total f)) M n := by
  apply Binary.good_of_sheet
  intro i hi
  exact (block_at u f room (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _))).trans
    (Lift.stream_left _ _ hi)

theorem row_written (u : Word M) (f : Nat → Gate.Bits)
    (room : Binary.span n + k * Gate.rowSpan n s ≤ total) (hr : r < k) :
    Gate.Writes (append u (repliesWord n s k total f))
      (row (M+Binary.span n) (Gate.rowSpan n s) r) (Gate.rowSpan n s) (f r) := by
  intro i hi
  have low := Gate.cell_lt hr hi
  unfold row
  rw [Nat.add_assoc,Nat.add_assoc]
  refine (block_at u f room (Nat.add_lt_add_left low _)).trans ?_
  refine (Lift.stream_right _ _ low).trans ?_
  exact (Lift.in_word _ low).trans (rowBits_at f r hi)

theorem replies_at (u : Word M) (h : Gate.Presents n s T p)
    (room : Binary.span n + k * Gate.rowSpan n s ≤ total)
    (req : Nat → Input (Pin n)) :
    ∃ y : Word total, Binary.Good (append u y) M n ∧ ∀ r, r < k →
      ∃ v, Gate.Writes (append u y) (row (M+Binary.span n) (Gate.rowSpan n s) r)
        (Gate.rowSpan n s) v ∧ Gate.OnPins n v (req r) ∧ Gate.Row n s T v := by
  obtain ⟨f,ok⟩ := select_rows h req k
  exact ⟨repliesWord n s k total f,sheet_written u f room,
    fun r hr => ⟨f r,row_written u f room hr,ok r hr⟩⟩

theorem replies (u : Word M) (h : Gate.Presents n s T p)
    (room : Binary.span n + 15 * Gate.rowSpan n s ≤ total)
    (req : Nat → Input (Pin n)) :
    ∃ y : Word total, Binary.Good (append u y) M n ∧ ∀ r, r < 15 →
      ∃ v, Gate.Writes (append u y) (row (M+Binary.span n) (Gate.rowSpan n s) r)
        (Gate.rowSpan n s) v ∧ Gate.OnPins n v (req r) ∧ Gate.Row n s T v :=
  replies_at u h room req

end PNP.Pure.Tape.TraceBound.Trial

#print axioms PNP.Pure.Tape.TraceBound.Trial.select_rows
#print axioms PNP.Pure.Tape.TraceBound.Trial.rowBits_at
#print axioms PNP.Pure.Tape.TraceBound.Trial.block_at
#print axioms PNP.Pure.Tape.TraceBound.Trial.sheet_written
#print axioms PNP.Pure.Tape.TraceBound.Trial.row_written
#print axioms PNP.Pure.Tape.TraceBound.Trial.replies_at
#print axioms PNP.Pure.Tape.TraceBound.Trial.replies
