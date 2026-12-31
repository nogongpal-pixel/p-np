import PNP.PureLengthData

/-!
# Bounded tests for addresses and initial facts

Only program positions depend on the binary row offset. State,
head and cell positions use the original tableau address formulas.
-/

namespace PNP.Pure.Tape.LengthCode

open Universal Cursor

variable {A : Type} {C : Ctx A} {p L R h I t q a u b w : A → Nat}

theorem base_expr (len : Expr C p) (l : Expr C L) :
    Expr C (fun v => base (p v) (L v)) :=
  len.add (size_form l)

theorem row_expr (len : Expr C p) (l : Expr C L) (id : Expr C I) :
    Expr C (fun v => row (p v) (L v) (I v)) :=
  TraceBound.Binary.slot_expr (base_expr len l) l id

theorem instruction_read (_len : Expr C p) (_l : Expr C L) (r : Expr C R) (start : Expr C h)
    (tag : Expr C t) (s : Expr C q) (old : Expr C a) (next : Expr C u)
    (write : Expr C b) (dir : Expr C w) :
    Holds C (fun _ x v =>
      (record x (p v) (L v) (R v) (h v)).program
        (t v) (q v) (a v) (u v) (b v) (w v) = true) :=
  (start.add (r.next.add (place_form r tag s old next write dir))).bit

theorem flag_read (len : Expr C p) (l : Expr C L) (r : Expr C R) (start : Expr C h)
    (tag : Nat) (s : Expr C q) :
    Holds C (fun _ x v => (record x (p v) (L v) (R v) (h v)).flag tag (q v)) :=
  have z := Cursor.number C 0
  instruction_read len l r start (Cursor.number C tag) s z z z z

theorem letter_read (len : Expr C p) (l : Expr C L) (r : Expr C R) (start : Expr C h)
    (i : Expr C t) (s : Expr C a) :
    Holds C (fun _ x v =>
      (record x (p v) (L v) (R v) (h v)).letter (Lift.stream x (t v)) (a v)) :=
  (i.bit.falseBit.and (flag_read len l r start 2 s)).or
    (i.bit.and (flag_read len l r start 3 s))

theorem begin_read (len : Var C p) (l : Var C L) (r : Var C R) (start : Expr C h) :
    Holds C (fun _ x v =>
      DiagonalTime.Begin (record x (p v) (L v) (R v) (h v)) (L v) (R v) (p v)) := by
  unfold DiagonalTime.Begin All
  have z := Cursor.number C 0
  refine (DiagonalTime.head_form R l.expr len.expr z z).and (Holds.and ?_ ?_)
  · apply r.upTo
    have q := (current C).expr
    exact (flag_read len.prev.expr l.prev.expr r.prev.expr start.prev 0 q).imp
      (DiagonalTime.state_form (fun v => R v.1) l.prev.expr len.prev.expr z.prev q)
  · apply r.upTo
    have a := (current C).expr
    have blank := flag_read len.prev.expr l.prev.expr r.prev.expr start.prev 1 a
    refine Holds.and ?_ (blank.imp ?_)
    · apply len.prev.below
      have i := (current C.more).expr
      have old := letter_read len.prev.prev.expr l.prev.prev.expr r.prev.prev.expr
        start.prev.prev i a.prev
      exact old.imp (DiagonalTime.cell_form (fun v => R v.1.1) l.prev.prev.expr
        len.prev.prev.expr z.prev.prev i a.prev)
    · apply l.prev.upTo
      have i := current C.more
      exact (len.prev.prev.le i).imp (DiagonalTime.cell_form (fun v => R v.1.1)
        l.prev.prev.expr len.prev.prev.expr z.prev.prev i.expr a.prev)

end PNP.Pure.Tape.LengthCode

#print axioms PNP.Pure.Tape.LengthCode.base_expr
#print axioms PNP.Pure.Tape.LengthCode.row_expr
#print axioms PNP.Pure.Tape.LengthCode.instruction_read
#print axioms PNP.Pure.Tape.LengthCode.flag_read
#print axioms PNP.Pure.Tape.LengthCode.letter_read
#print axioms PNP.Pure.Tape.LengthCode.begin_read
