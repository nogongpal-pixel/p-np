import PNP.PureGateEncode
import PNP.PureGateDecode
import PNP.PureGateWrites
import PNP.PureGateTest

/-!
# Circuit records characterize the size bound

The record depends on n, s and the program, not on the pin values.
The evaluation row may be chosen after the pin values are specified.
A valid table remains the same circuit when copied to a different word.
-/

namespace PNP.Pure.Tape.TraceBound.Gate

variable {n s : Nat} {T : Bits} {u : Input (Pin n)}

theorem Design.complete (h : Design n s T) (u : Input (Pin n)) :
    ∃ v, OnPins n v u ∧ Row n s T v := by
  obtain ⟨P, e⟩ := h.stamped
  exact e.rows u

theorem Design.unique_output (h : Design n s T) {v w : Bits}
    (a : OnPins n v u) (b : OnPins n w u) (r : Row n s T v) (t : Row n s T w) :
    v (outOff n s) = w (outOff n s) := by
  obtain ⟨_, _, e⟩ := program_of_design h
  exact (e.2 u v a r).trans (e.2 u w b t).symm

theorem record_iff (n s : Nat) (f : Input (Pin n) → Bool) :
    (∃ p : Program (Pin n), p.size ≤ s ∧ ∀ u, output p u = f u) ↔
    ∃ T, Design n s T ∧ ∀ u v, OnPins n v u → Row n s T v → v (outOff n s) = f u := by
  constructor
  · rintro ⟨p, len, e⟩
    obtain ⟨T, d, a⟩ := design_of_program p len
    exact ⟨T, d, fun u v pin r => (a.2 u v pin r).trans (e u)⟩
  · rintro ⟨T, d, a⟩
    obtain ⟨p, len, e⟩ := program_of_design d
    refine ⟨p, len, ?_⟩
    intro u
    obtain ⟨v, pin, r, g⟩ := e.complete u
    exact g.symm.trans (a u v pin r)

variable {M : Nat} {z : Word M} {base row : Nat}

theorem field_writes (z : Word M) (base k : Nat) : Writes z base k (field z base) :=
  fun _ _ => rfl

theorem Valid.program (h : Valid z base n s) :
    ∃ p : Program (Pin n), p.size ≤ s ∧ Presents n s (field z base) p :=
  program_of_design h

theorem Valid.read (h : Valid z base n s) :
    ∃ p : Program (Pin n), p.size ≤ s ∧
      ∀ row, Eval z base n s row → outputAt z row n s = output p (pins z n row) := by
  obtain ⟨p, len, e⟩ := h.program
  exact ⟨p, len, fun _ r => e.sound (field_writes _ _ _) r _ (fun _ => rfl)⟩

end PNP.Pure.Tape.TraceBound.Gate

#print axioms PNP.Pure.Tape.TraceBound.Gate.Design.complete
#print axioms PNP.Pure.Tape.TraceBound.Gate.Design.unique_output
#print axioms PNP.Pure.Tape.TraceBound.Gate.record_iff
#print axioms PNP.Pure.Tape.TraceBound.Gate.field_writes
#print axioms PNP.Pure.Tape.TraceBound.Gate.Valid.program
#print axioms PNP.Pure.Tape.TraceBound.Gate.Valid.read
