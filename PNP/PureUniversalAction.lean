import PNP.PureUniversalInitial

/-!
# Checking the transition and preservation clauses

The number of nested quantifiers is fixed. The ranges are positions
in the input to the verifier. They do not affect the control table.
-/

namespace PNP.Pure.Tape.Universal

open Cursor

variable {A : Type} {C : Ctx A} {L R n t h q a u b w j : A → Nat}

theorem moves_readable (pos : Var C h) (dir : Var C w) (dest : Var C j) :
    Holds C (fun _ _ v => Moves (h v) (w v) (j v)) :=
  ((dir.value 0).and (((pos.value 0).and (dest.value 0)).or
    (dest.expr.next.eq pos))).or (((dir.value 1).and (dest.eq pos)).or
    ((dir.value 2).and (pos.expr.next.eq dest)))

theorem update_readable (R : A → Nat) (l : Var C L) (time : Var C t)
    (pos : Var C h) (next : Var C u) (write : Var C b) (dir : Var C w) :
    Holds C (fun _ x v =>
      Update (data x (L v) (R v)) (L v) (t v) (h v) (u v) (b v) (w v)) := by
  unfold Update All
  have later := time.expr.next
  refine (state_form R l.expr later next.expr).and
    ((cell_form R l.expr later pos.expr write.expr).and ?_)
  apply l.upTo
  exact (moves_readable pos.prev dir.prev (current C)).imp
    (head_form _ l.prev.expr later.prev (current C).expr)

theorem effect_readable (l : Var C L) (r : Var C R) (time : Var C t)
    (pos : Var C h) (state : Var C q) (read : Var C a) :
    Holds C (fun _ x v =>
      All (R v) fun u => All (R v) fun b => All (R v) fun w =>
        (data x (L v) (R v)).program 5 (q v) (a v) u b w = true →
          Update (data x (L v) (R v)) (L v) (t v) (h v) u b w) := by
  unfold All
  apply r.upTo
  apply r.prev.upTo
  apply r.prev.prev.upTo
  have ns := (current C).prev.prev
  have out := (current C.more).prev
  have d := current C.more.more
  have check := program_form (fun v => L v.1.1.1) r.prev.prev.prev.expr (Cursor.number _ 5)
    state.prev.prev.prev.expr read.prev.prev.prev.expr ns.expr out.expr d.expr
  exact check.imp
    (update_readable _ l.prev.prev.prev time.prev.prev.prev pos.prev.prev.prev ns out d)

theorem act_readable (l : Var C L) (r : Var C R) (time : Var C t) :
    Holds C (fun _ x v => Act (data x (L v) (R v)) (L v) (R v) (t v)) := by
  unfold Act All
  apply l.upTo
  have i := current C
  refine (head_form _ l.prev.expr time.prev.expr i.expr).imp ?_
  apply r.prev.upTo
  have s := current C.more
  refine (state_form _ l.prev.prev.expr time.prev.prev.expr s.expr).imp ?_
  apply r.prev.prev.upTo
  have y := current C.more.more
  exact (cell_form _ l.prev.prev.prev.expr time.prev.prev.prev.expr i.prev.prev.expr y.expr).imp
    (effect_readable l.prev.prev.prev r.prev.prev.prev time.prev.prev.prev i.prev.prev s.prev y)

theorem keep_readable (l : Var C L) (r : Var C R) (time : Var C t) :
    Holds C (fun _ x v => Keep (data x (L v) (R v)) (L v) (R v) (t v)) := by
  unfold Keep All
  apply l.upTo
  have h := current C
  refine (head_form _ l.prev.expr time.prev.expr h.expr).imp ?_
  apply l.prev.upTo
  have i := current C.more
  refine (i.eq h.prev).not.imp ?_
  apply r.prev.prev.upTo
  have a := (current C.more.more).expr
  have bound := l.prev.prev.prev.expr
  have tick := time.prev.prev.prev.expr
  exact (cell_form _ bound tick i.prev.expr a).imp (cell_form _ bound tick.next i.prev.expr a)

theorem final_readable (l : Var C L) (r : Var C R) :
    Holds C (fun _ x v => Final (data x (L v) (R v)) (L v) (R v)) := by
  unfold Final All
  apply r.upTo
  exact (state_form _ l.prev.expr l.prev.expr (current C).expr).imp
    (flag_form _ r.prev.expr 4 (current C).expr)

theorem tableau_readable (l : Var C L) (r : Var C R) (s : Var C n) :
    Holds C (fun _ x v => Tableau (data x (L v) (R v)) (L v) (R v) (n v)) := by
  unfold Tableau All
  refine (initial_readable l r s).and (Holds.and ?_ (final_readable l r))
  apply l.upTo
  have i := current C
  exact (i.lt l.prev).imp ((act_readable l.prev r.prev i).and (keep_readable l.prev r.prev i))

end PNP.Pure.Tape.Universal

#print axioms PNP.Pure.Tape.Universal.moves_readable
#print axioms PNP.Pure.Tape.Universal.update_readable
#print axioms PNP.Pure.Tape.Universal.effect_readable
#print axioms PNP.Pure.Tape.Universal.act_readable
#print axioms PNP.Pure.Tape.Universal.keep_readable
#print axioms PNP.Pure.Tape.Universal.final_readable
#print axioms PNP.Pure.Tape.Universal.tableau_readable
