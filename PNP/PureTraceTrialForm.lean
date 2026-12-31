import PNP.PureTraceTrialData
import PNP.PureBinary
import PNP.PureUniversalPorts

/-!
# Cursor formulas for the tuple coordinates

A fixed finite conjunction can be expanded outside the input logic.
Its index does not need to reside in a bounded machine register.
-/

namespace PNP.Pure.Tape.TraceBound.Trial

open Cursor

variable {A : Type} {C : Ctx A}
  {n R s base span off t h i j w : A → Nat}

theorem finite_all (k : Nat) {P : ∀ M, Word M → A → Nat → Prop}
    (one : ∀ r, r < k → Holds C (fun M z x => P M z x r)) :
    Holds C (fun M z x => ∀ r, r < k → P M z x r) := by
  induction k with
  | zero =>
    have atom := (Cursor.number C 0).endAt
    exact (atom.imp atom).congr fun _ _ _ =>
      ⟨fun _ => id,fun _ r lt => (Nat.not_lt_zero r lt).elim⟩
  | succ k ih =>
    have front := ih (fun r low => one r (Nat.lt_succ_of_lt low))
    apply (front.and (one k (Nat.lt_succ_self k))).congr
    intro M z x
    constructor
    · intro all
      exact ⟨fun r low => all r (Nat.lt_succ_of_lt low),all k (Nat.lt_succ_self k)⟩
    · intro both r low
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ low) with
      | inl lt => exact both.1 r lt
      | inr eq =>
        subst r
        exact both.2

theorem row_form (hb : Expr C base) (hs : Expr C span) (r : Nat) :
    Expr C (fun x => row (base x) (span x) r) :=
  hb.add ((Cursor.number C r).mul hs)

theorem shift_form (hn : Expr C n) (hb : Expr C base) (hs : Expr C span)
    (r d : Nat) : Expr C (fun x => shift (n x) (base x) (span x) r d) :=
  (row_form hb hs r).add ((Cursor.number C d).mul hn.next)

theorem early_form (hn : Var C n) (hi : Expr C i) :
    Holds C (fun _ z x => numberAt z (n x) (i x) < 2^(n x)) :=
  ((Binary.leTop_holds hn hi).and (Binary.atTop_holds hn hi).not).congr
    fun _ _ _ => ⟨fun low => ⟨Nat.le_of_lt low,Nat.ne_of_lt low⟩,
      fun ok => Nat.lt_of_le_of_ne ok.1 ok.2⟩

theorem ready_form (hn : Var C n) (ht : Expr C t) (hh : Expr C h)
    (hi : Expr C i) (hj : Expr C j) :
    Holds C (fun _ z x => Ready (n x) (numberAt z (n x) (t x))
      (numberAt z (n x) (h x)) (numberAt z (n x) (i x)) (numberAt z (n x) (j x))) :=
  (early_form hn ht).and ((Binary.leTop_holds hn hh).and
    ((Binary.leTop_holds hn hi).and (Binary.leTop_holds hn hj)))

theorem blank_form (hn : Var C n) (hs : Expr C s) (hi : Expr C i) :
    Holds C (fun _ z x => FirstBlank (small z (s x) (n x)) (n x)
      (numberAt z (n x) (i x))) := by
  unfold FirstBlank
  apply hn.below
  exact (Binary.small_holds hs.prev hn.prev hi.prev (current C).expr).not.and
    (Binary.small_holds hs.prev hn.prev hi.prev
      (hn.prev.expr.add (current C).expr)).not

theorem shifted_form (hn : Var C n) (hs : Expr C s) (hh : Expr C h)
    (hw : Var C w) (hj : Expr C j) :
    Holds C (fun _ z x => Shifted (small z (s x) (n x) 0)
      (numberAt z (n x) (h x)) (w x) (numberAt z (n x) (j x))) :=
  ((hw.value 0).and (((Binary.small_holds hs hn hh (Cursor.number C 0)).and
    (Binary.small_holds hs hn hj (Cursor.number C 0))).or (Binary.next_holds hn hj hh))).or
    (((hw.value 1).and (Binary.equal_holds hn hj hh)).or
      ((hw.value 2).and (Binary.next_holds hn hh hj)))

end PNP.Pure.Tape.TraceBound.Trial

#print axioms PNP.Pure.Tape.TraceBound.Trial.finite_all
#print axioms PNP.Pure.Tape.TraceBound.Trial.row_form
#print axioms PNP.Pure.Tape.TraceBound.Trial.shift_form
#print axioms PNP.Pure.Tape.TraceBound.Trial.early_form
#print axioms PNP.Pure.Tape.TraceBound.Trial.ready_form
#print axioms PNP.Pure.Tape.TraceBound.Trial.blank_form
#print axioms PNP.Pure.Tape.TraceBound.Trial.shifted_form
