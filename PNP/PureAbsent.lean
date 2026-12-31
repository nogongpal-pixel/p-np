import PNP.PureAbsentInitial

/-!
# A bounded test for the absence of a mark

All four address witnesses range over 0 through L. The correctness
statement in missing_iff relates this bounded test to the actual four
fields of the source word when the small-index sheet is valid.
-/

namespace PNP.Pure.Tape.TraceBound.Absent

open PNP.Pure.Tape.Universal PNP.Pure.Tape.Cursor

variable {A : Type} {C : Ctx A} {L R S n tag t i a : A → Nat}

theorem marked_form (R : A → Nat) (l : Expr C L) (kind : Var C tag)
    (time : Expr C t) (pos : Expr C i) (symbol : Expr C a) :
    Holds C (fun _ z x => Marked (data' z (L x) (R x)) (tag x) (t x) (i x) (a x)) :=
  ((kind.value 1).and (state_form R l time pos)).or
    (((kind.value 2).and (head_form R l time pos)).or
      ((kind.value 3).and (cell_form R l time pos symbol)))

theorem missing_form (l : Var C L) (r : Var C R) (s : Expr C S) (hn : Var C n) :
    Holds C (fun _ z x => Missing z (L x) (R x) (S x) (n x)) := by
  unfold Missing
  apply Binary.exists_upTo l
  apply Binary.exists_upTo l.prev
  apply Binary.exists_upTo l.prev.prev
  apply Binary.exists_upTo l.prev.prev.prev
  have kind := (current C).prev.prev.prev
  have time := (current C.more).prev.prev
  have pos := (current C.more.more).prev
  have sym := current C.more.more.more
  have len := l.prev.prev.prev.prev
  have rad := r.prev.prev.prev.prev.expr
  have base := s.prev.prev.prev.prev
  have digits := hn.prev.prev.prev.prev
  have yes := marked_form (fun x => R x.1.1.1.1) len.expr kind time.expr pos.expr sym.expr
  refine (Address.at_form base rad len digits 0 kind).and ?_
  refine (Address.at_form base rad len digits 1 time).and ?_
  refine (Address.at_form base rad len digits 2 pos).and ?_
  exact (Address.at_form base rad len digits 3 sym).and yes.not

end PNP.Pure.Tape.TraceBound.Absent

#print axioms PNP.Pure.Tape.TraceBound.Absent.marked_form
#print axioms PNP.Pure.Tape.TraceBound.Absent.missing_form
