import PNP.PureControlSize

/-!
# From bounded cursor syntax to a single finite head control

The same time bound suffices. The command determines all labels, head
addresses and transitions before any input or execution is supplied.
-/

namespace PNP.Pure.Tape.Cursor

open ControlCode

variable {c : Cmd} {t : Nat → Nat} {F : Family}

theorem compile_exact (dec : Computes c t F) :
    Heads.Bounded (control (assemble c)) t F := by
  intro n x
  obtain ⟨s,b,k,le,exec,correct⟩ := dec n x
  obtain ⟨j,bound,run⟩ := run_from_zero exec
  exact ⟨j,b,Nat.le_trans bound le,run,correct⟩

theorem compile (poly : Poly t) (dec : Computes c t F) :
    ∃ (I Q : Type) (C : Heads.Control I Q) (p : Nat → Nat),
      Poly p ∧ Heads.Bounded C p F :=
  ⟨_,_,control (assemble c),t,poly,compile_exact dec⟩


end PNP.Pure.Tape.Cursor

#print axioms PNP.Pure.Tape.Cursor.compile_exact
#print axioms PNP.Pure.Tape.Cursor.compile
