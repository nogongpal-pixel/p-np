import PNP.PureUniversalPorts

/-!
# Formulas for the boundary markers and initial tableau facts
-/

namespace PNP.Pure.Tape.Universal

open Cursor

variable {A : Type} {C : Ctx A} {L R n a : A → Nat}

theorem head_readable (r : Var C R) :
    Holds C (fun _ x v => HeaderOK x (R v)) := by
  unfold HeaderOK
  refine r.expr.bit.falseBit.and ?_
  apply r.below
  exact (current C).expr.bit

theorem gap_readable (r : Var C R) (s : Var C n) :
    Holds C (fun _ x v => GapOK x (R v) (n v)) := by
  unfold GapOK
  refine (slot_form r.expr s.expr 2).bit.and ?_
  apply s.below
  exact (slot_form r.prev.expr (current C).expr 2).bit.falseBit

theorem shape_readable (l : Var C L) (r : Var C R) (s : Var C n) :
    Holds C (fun _ x v => Shape x (L v) (R v) (n v)) :=
  (l.expr.add (size_form l.expr)).endAt.and (((Cursor.number C 2).le r).and
    ((r.le l).and (((s.expr.add s.expr).le l).and
      ((head_readable r).and (gap_readable r s)))))

theorem letter_form {y : ∀ m, Word m → A → Bool} (L : A → Nat)
    (r : Expr C R) (i : Expr C a) (read : Holds C (fun m x v => y m x v = true)) :
    Holds C (fun m x v => (data x (L v) (R v)).letter (y m x v) (a v)) :=
  (read.falseBit.and (flag_form L r 2 i)).or (read.and (flag_form L r 3 i))

theorem initial_readable (l : Var C L) (r : Var C R) (s : Var C n) :
    Holds C (fun _ x v => Initial (data x (L v) (R v)) (L v) (R v) (n v)) := by
  unfold Initial All
  refine (head_form R l.expr (Cursor.number C 0) (Cursor.number C 0)).and (Holds.and ?_ ?_)
  · apply r.upTo
    exact (flag_form _ r.prev.expr 0 (current C).expr).imp
      (state_form _ l.prev.expr (Cursor.number _ 0) (current C).expr)
  · apply r.upTo
    let a' := (current C).expr
    refine Holds.and ?_ ((flag_form _ r.prev.expr 1 a').imp ?_)
    · apply s.prev.upTo
      have i := current C.more
      have ll := l.prev.prev.expr
      have rr := r.prev.prev.expr
      refine (i.lt s.prev.prev).imp (Holds.and ?_ ?_)
      · exact (letter_form _ rr a'.prev (input_form _ rr i.expr)).imp
          (cell_form _ ll (Cursor.number _ 0) i.expr a'.prev)
      · exact (letter_form _ rr a'.prev (guess_form _ ll i.expr)).imp
          (cell_form _ ll (Cursor.number _ 0) (s.prev.prev.expr.add i.expr) a'.prev)
    · apply l.prev.upTo
      have i := current C.more
      have nn := s.prev.prev.expr
      exact ((nn.add nn).le i).imp
        (cell_form _ l.prev.prev.expr (Cursor.number _ 0) i.expr a'.prev)

end PNP.Pure.Tape.Universal

#print axioms PNP.Pure.Tape.Universal.head_readable
#print axioms PNP.Pure.Tape.Universal.gap_readable
#print axioms PNP.Pure.Tape.Universal.shape_readable
#print axioms PNP.Pure.Tape.Universal.letter_form
#print axioms PNP.Pure.Tape.Universal.initial_readable
