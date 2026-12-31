import PNP.PureLengthRead

/-!
# A single deterministic polynomial-time check

Five bounded quantifiers select the fields. All positions read below
are arithmetic expressions in bounded variables. The formulas for an
update and an unchanged cell are independent of the program offset.
-/

namespace PNP.Pure.Tape.LengthCode

open Universal Cursor

variable {A : Type} {C : Ctx A} {p L R h I t q a pos : A → Nat}

theorem effect_read (len : Var C p) (l : Var C L) (r : Var C R) (start : Expr C h)
    (time : Var C t) (atHead : Var C pos) (state : Var C q) (old : Var C a) :
    Holds C (fun _ x v =>
      All (R v) fun u => All (R v) fun b => All (R v) fun w =>
        (record x (p v) (L v) (R v) (h v)).program 5 (q v) (a v) u b w = true →
          Update (record x (p v) (L v) (R v) (h v)) (L v) (t v) (pos v) u b w) := by
  unfold All
  apply r.upTo
  apply r.prev.upTo
  apply r.prev.prev.upTo
  have u := (current C).prev.prev
  have b := (current C.more).prev
  have w := current C.more.more
  have s := len.prev.prev.prev
  have y := l.prev.prev.prev
  have gate := instruction_read s.expr y.expr r.prev.prev.prev.expr start.prev.prev.prev
    (Cursor.number _ 5) state.prev.prev.prev.expr old.prev.prev.prev.expr u.expr b.expr w.expr
  exact gate.imp (DiagonalTime.update_readable (fun v => R v.1.1.1)
    y s time.prev.prev.prev atHead.prev.prev.prev u b w)

theorem act_read (len : Var C p) (l : Var C L) (r : Var C R) (start : Expr C h)
    (time : Var C t) :
    Holds C (fun _ x v =>
      Act (record x (p v) (L v) (R v) (h v)) (L v) (R v) (t v)) := by
  unfold Act All
  apply l.upTo
  have atHead := current C
  refine (DiagonalTime.head_form (fun v => R v.1)
    l.prev.expr len.prev.expr time.prev.expr atHead.expr).imp ?_
  apply r.prev.upTo
  have state := current C.more
  refine (DiagonalTime.state_form (fun v => R v.1.1) l.prev.prev.expr
    len.prev.prev.expr time.prev.prev.expr state.expr).imp ?_
  apply r.prev.prev.upTo
  have old := current C.more.more
  have s := len.prev.prev.prev
  have y := l.prev.prev.prev
  have time' := time.prev.prev.prev
  exact (DiagonalTime.cell_form (fun v => R v.1.1.1)
    y.expr s.expr time'.expr atHead.prev.prev.expr old.expr).imp
    (effect_read s y r.prev.prev.prev start.prev.prev.prev time' atHead.prev.prev state.prev old)

theorem final_read (len : Var C p) (l : Var C L) (r : Var C R) (start : Expr C h) :
    Holds C (fun _ x v => Final (record x (p v) (L v) (R v) (h v)) (L v) (R v)) := by
  unfold Final All
  apply r.upTo
  have q := (current C).expr
  exact (DiagonalTime.state_form (fun v => R v.1) l.prev.expr len.prev.expr l.prev.expr q).imp
    (flag_read len.prev.expr l.prev.expr r.prev.expr start.prev 4 q)

theorem run_read (len : Var C p) (l : Var C L) (r : Var C R) (start : Expr C h) :
    Holds C (fun _ x v =>
      DiagonalTime.Run (record x (p v) (L v) (R v) (h v)) (L v) (R v) (p v)) := by
  unfold DiagonalTime.Run All
  refine (begin_read len l r start).and (Holds.and ?_ (final_read len l r start))
  apply l.upTo
  have t := current C
  exact (t.lt l.prev).imp ((act_read len.prev l.prev r.prev start.prev t).and
    (DiagonalTime.keep_readable l.prev r.prev len.prev t))

theorem test_read (len : Var C p) (l : Var C L) (r : Var C R) (id : Var C I) :
    Holds C (fun _ x v => Test x (p v) (L v) (R v) (I v)) :=
  (TraceBound.Binary.good_holds (base_expr len.expr l.expr) l).and
    (run_read len l r (row_expr len.expr l.expr id.expr))

theorem verify_p : InP verify := by
  apply Holds.closed
  unfold verify
  apply some_pos
  apply some_pos
  apply some_pos
  apply some_pos
  apply some_pos
  have n := (current emptyCtx).prev.prev.prev.prev
  have p := (current emptyCtx.more).prev.prev.prev
  have l := (current emptyCtx.more.more).prev.prev
  have r := (current emptyCtx.more.more.more).prev
  have i := current emptyCtx.more.more.more.more
  exact (total_expr n.expr p.expr l.expr r.expr i.expr).endAt.and (test_read p l r i)

end PNP.Pure.Tape.LengthCode

#print axioms PNP.Pure.Tape.LengthCode.effect_read
#print axioms PNP.Pure.Tape.LengthCode.act_read
#print axioms PNP.Pure.Tape.LengthCode.final_read
#print axioms PNP.Pure.Tape.LengthCode.run_read
#print axioms PNP.Pure.Tape.LengthCode.test_read
#print axioms PNP.Pure.Tape.LengthCode.verify_p
