import PNP.PureHierarchyPorts

/-!
# Inspecting the table length and all cells of the starting word
-/

namespace PNP.Pure.Tape.DiagonalTime

open Universal Cursor

variable {A : Type} {C : Ctx A} {L R n a : A → Nat}

theorem form_read (l : Var C L) (r : Var C R) (s : Var C n) :
    Holds C (fun _ x v => Form x (L v) (R v) (n v)) :=
  (s.expr.add (size_form l.expr)).endAt.and
    (((Cursor.number C 2).le r).and ((r.le l).and (((s.expr.add s.expr).le l).and
      (((header_form r.expr).le s).and (head_readable r)))))

theorem letter_form {y : ∀ m, Word m → A → Bool} (L : A → Nat)
    (r : Expr C R) (p : Expr C n) (i : Expr C a) (test : Holds C (fun m x v => y m x v = true)) :
    Holds C (fun m x v => (ports x (L v) (R v) (n v)).letter (y m x v) (a v)) :=
  (test.falseBit.and (flag_form L r p 2 i)).or (test.and (flag_form L r p 3 i))

theorem initial_readable (l : Var C L) (r : Var C R) (s : Var C n) :
    Holds C (fun _ x v => Begin (ports x (L v) (R v) (n v)) (L v) (R v) (n v)) := by
  unfold Begin All
  refine (head_form R l.expr s.expr (Cursor.number C 0) (Cursor.number C 0)).and (Holds.and ?_ ?_)
  · apply r.upTo
    exact (flag_form _ r.prev.expr s.prev.expr 0 (current C).expr).imp
      (state_form _ l.prev.expr s.prev.expr (Cursor.number _ 0) (current C).expr)
  · apply r.upTo
    let a' := (current C).expr
    refine Holds.and ?_ ((flag_form _ r.prev.expr s.prev.expr 1 a').imp ?_)
    · apply s.prev.below
      have i := current C.more
      have n' := s.prev.prev.expr
      exact (letter_form _ r.prev.prev.expr n' a'.prev (input_form _ _ _ i.expr)).imp
        (cell_form _ l.prev.prev.expr n' (Cursor.number _ 0) i.expr a'.prev)
    · apply l.prev.upTo
      have i := current C.more
      exact (s.prev.prev.le i).imp
        (cell_form _ l.prev.prev.expr s.prev.prev.expr (Cursor.number _ 0) i.expr a'.prev)

end PNP.Pure.Tape.DiagonalTime

#print axioms PNP.Pure.Tape.DiagonalTime.form_read
#print axioms PNP.Pure.Tape.DiagonalTime.letter_form
#print axioms PNP.Pure.Tape.DiagonalTime.initial_readable
