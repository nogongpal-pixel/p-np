import PNP.PureTestLayout

/-!
# Local checks for the two-block encoding
-/

namespace PNP.Pure.Tape.TraceBound.Test

open Universal Lift Cursor

variable {B : Type} {C : Ctx B} {A U n s R : B → Nat}

theorem gap_split {m : Nat} (z : Word m) (i : Nat) :
    Gap z (i+i) ↔ stream z (3*(i+i)+2) = true ∧
      ∀ j, j < i → stream z (3*j+2) = false ∧ stream z (3*(i+j)+2) = false := by
  constructor
  · exact fun h => ⟨h.1,fun _ lo => ⟨h.2 _ (Nat.lt_add_right _ lo),
      h.2 _ (Nat.add_lt_add_left lo _)⟩⟩
  · rintro ⟨mark,clear⟩
    refine ⟨mark,fun j hj => ?_⟩
    rcases Nat.lt_or_ge j i with lo | hi
    · exact (clear j lo).1
    · obtain ⟨k,rfl⟩ := difference hi
      exact (clear k (Nat.lt_of_add_lt_add_left hj)).2

theorem field_form (h : Expr C n) (d : Nat) :
    Holds C (fun _ x v => stream x (3*n v+d) = true) :=
  (((Cursor.number _ 3).mul h).add (Cursor.number _ d)).bit

theorem gap_form (h : Var C n) :
    Holds C (fun _ x v => Gap x (n v+n v)) := by
  refine Holds.congr ?_ fun _ x v => gap_split x (n v)
  refine (field_form (h.expr.add h.expr) 2).and ?_
  apply h.below
  have i := (current C).expr
  exact (field_form i 2).falseBit.and (field_form (h.prev.expr.add i) 2).falseBit

theorem leader_form (r : Var C R) :
    Holds C (fun _ z v => Leader z (R v)) := by
  unfold Leader
  refine (field_form r.expr 1).falseBit.and ?_
  apply r.below
  exact field_form (current C).expr 1

theorem shape_form (a : Var C A) (h : Var C n) (k : Var C s) (r : Var C R) :
    Holds C (fun _ z v => Shape z (A v) (n v) (s v) (R v)) := by
  have full := ((Cursor.number _ 3).mul ((h.expr.add h.expr).add k.expr)).eq a
  exact ((Cursor.number _ 1).le k).and ((full.congr (fun _ _ _ => ⟨Eq.symm,Eq.symm⟩)).and
    ((gap_form h).and (((Cursor.number _ 2).le r).and
      (((header_form r.expr).le h).and (leader_form r)))))

theorem place_form (a : Var C A) (u : Var C U) :
    Holds C (fun _ z v => Place z (A v) (U v)) :=
  ((a.expr.add (Gate.tableSize_expr a.expr a.expr)).eq u).and
    (u.expr.add ((Binary.span_expr u.expr).add
      ((Cursor.number _ 15).mul (Gate.rowSpan_expr u.expr u.expr)))).endAt

theorem demand_form (a : Var C A) (u : Var C U) (h : Var C n)
    (k : Var C s) (r : Var C R) :
    Holds C (fun _ z v => Demand z (A v) (U v) (n v) (s v) (R v)) := by
  have base := u.expr.add (Binary.span_expr h.expr)
  have size := Gate.rowSpan_expr h.expr k.expr
  have off := Gate.outOff_expr h.expr k.expr
  unfold Demand
  refine ((Binary.good_holds u.expr h).and ?_).imp (Trial.checks_form h r u.expr base size off)
  apply Trial.finite_all 15
  intro i _
  exact Gate.eval_holds a.expr h k (Trial.row_form base size i)

theorem clean_p : InP clean := by
  apply Holds.closed
  unfold clean
  apply some_pos
  apply some_pos
  apply some_pos
  apply some_pos
  apply some_pos
  have a := (current emptyCtx).prev.prev.prev.prev
  have u := (current emptyCtx.more).prev.prev.prev
  have h := (current emptyCtx.more.more).prev.prev
  have k := (current emptyCtx.more.more.more).prev
  have r := current emptyCtx.more.more.more.more
  exact (place_form a u).and ((shape_form a h k r).and
    ((Gate.valid_holds a.expr h k).and (demand_form a u h k r)))

theorem bad_np : InNP bad :=
  ⟨_,inner,complement_p clean_p,inner_poly,fun _ _ => Iff.rfl⟩

end PNP.Pure.Tape.TraceBound.Test

#print axioms PNP.Pure.Tape.TraceBound.Test.gap_split
#print axioms PNP.Pure.Tape.TraceBound.Test.field_form
#print axioms PNP.Pure.Tape.TraceBound.Test.gap_form
#print axioms PNP.Pure.Tape.TraceBound.Test.leader_form
#print axioms PNP.Pure.Tape.TraceBound.Test.shape_form
#print axioms PNP.Pure.Tape.TraceBound.Test.place_form
#print axioms PNP.Pure.Tape.TraceBound.Test.demand_form
#print axioms PNP.Pure.Tape.TraceBound.Test.clean_p
#print axioms PNP.Pure.Tape.TraceBound.Test.bad_np
