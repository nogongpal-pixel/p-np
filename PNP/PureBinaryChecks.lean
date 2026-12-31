import PNP.PureBinaryTop
import PNP.PureBinaryCarry
import PNP.PureBinarySheet

/-!
# Bounded tests for individual binary fields

The field length parameter n comes from a variable. The two field starts
and the row address may be arbitrary location expressions. For the pivot,
the existential quantifier can be restricted to positions at most n.
-/

namespace PNP.Pure.Tape.TraceBound.Binary

open PNP.Pure.Tape.Cursor PNP.Pure.Tape.Lift

variable {A : Type} {C : Ctx A} {n t i j q : A → Nat}

theorem same_holds (hi : Expr C i) (hj : Expr C j) :
    Holds C (fun _ z x => stream z (i x) = stream z (j x)) :=
  (hi.bit.iff hj.bit).congr fun _ _ _ => ⟨bit_congr,bool_agree⟩

theorem equal_holds (hn : Var C n) (hi : Expr C i) (hj : Expr C j) :
    Holds C (fun _ z x => Equal z (n x) (i x) (j x)) := by
  refine Holds.congr ?_ (fun _ _ _ => equal_iff)
  apply hn.upTo
  exact same_holds (hi.prev.add (current C).expr) (hj.prev.add (current C).expr)

theorem zero_holds (hn : Var C n) (hi : Expr C i) :
    Holds C (fun _ z x => value (a z (i x) (n x)) = 0) := by
  refine Holds.congr ?_ (fun _ _ _ => zero_iff)
  apply hn.upTo
  exact (hi.prev.add (current C).expr).bit.falseBit

theorem atTop_holds (hn : Var C n) (hi : Expr C i) :
    Holds C (fun _ z x => AtTop z (n x) (i x)) := by
  refine Holds.congr ?_ (fun _ _ _ => atTop_iff)
  refine (hi.add hn.expr).bit.and ?_
  apply hn.below
  exact (hi.prev.add (current C).expr).bit.falseBit

theorem leTop_holds (hn : Var C n) (hi : Expr C i) :
    Holds C (fun _ z x => LeTop z (n x) (i x)) :=
  ((hi.add hn.expr).bit.falseBit.or (atTop_holds hn hi)).congr fun _ _ _ => leTop_iff

theorem small_holds (ht : Expr C t) (hn : Var C n) (hi : Expr C i) (hq : Expr C q) :
    Holds C (fun _ z x => Small z (t x) (n x) (i x) (q x)) :=
  equal_holds hn hi (slot_expr ht hn.expr hq)

theorem exists_upTo {B : ∀ M, Word M → A → Nat → Prop}
    (hn : Var C n) (h : Holds C.more (fun M z x => B M z x.1 x.2)) :
    Holds C (fun M z x => ∃ p, p ≤ n x ∧ B M z x p) := by
  have chk := some_pos (C := C) (B := fun M z x p => p ≤ n x ∧ B M z x p)
    (((current C).le hn.prev).and h)
  refine Checks.congr chk ?_
  intro M z e valid
  constructor
  · rintro ⟨p,le,b⟩
    exact ⟨p,Nat.le_trans le (hn.bound valid),le,b⟩
  · rintro ⟨p,_,le,b⟩
    exact ⟨p,le,b⟩

theorem next_holds (hn : Var C n) (hi : Expr C i) (hj : Expr C j) :
    Holds C (fun _ z x => Next z (n x) (i x) (j x)) := by
  refine Holds.congr ?_ (fun _ _ _ => next_iff)
  apply exists_upTo hn
  have p := current C
  have u := current C.more
  refine (hi.prev.add p.expr).bit.falseBit.and ((hj.prev.add p.expr).bit.and (Holds.and ?_ ?_))
  · apply p.below
    exact (hi.prev.prev.add u.expr).bit.and (hj.prev.prev.add u.expr).bit.falseBit
  · apply hn.prev.upTo
    exact (p.prev.lt u).imp (same_holds (hi.prev.prev.add u.expr) (hj.prev.prev.add u.expr))

end PNP.Pure.Tape.TraceBound.Binary

#print axioms PNP.Pure.Tape.TraceBound.Binary.same_holds
#print axioms PNP.Pure.Tape.TraceBound.Binary.equal_holds
#print axioms PNP.Pure.Tape.TraceBound.Binary.zero_holds
#print axioms PNP.Pure.Tape.TraceBound.Binary.atTop_holds
#print axioms PNP.Pure.Tape.TraceBound.Binary.leTop_holds
#print axioms PNP.Pure.Tape.TraceBound.Binary.small_holds
#print axioms PNP.Pure.Tape.TraceBound.Binary.exists_upTo
#print axioms PNP.Pure.Tape.TraceBound.Binary.next_holds
