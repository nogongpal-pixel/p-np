import PNP.PureTraceTrialRule
import PNP.PureTraceTrialProof

/-!
# Bounded local testing of a positive computation tableau

The caller verifies the circuit description, gate evaluations, size
and layout of the input. These tests check the fifteen rows against all
bounded program and source indices. The time and tape coordinates are
not bounded registers. They remain binary, in the query rows.
-/

namespace PNP.Pure.Tape.TraceBound.Trial

open Cursor

variable {A : Type} {C : Ctx A} {n R s base span off : A → Nat}

theorem checks_form (hn : Var C n) (hR : Var C R) (hs : Expr C s)
    (hb : Expr C base) (hl : Expr C span) (ho : Expr C off) :
    Holds C (fun _ z x => Trial.Checks z (n x) (R x) (s x) (base x) (span x) (off x)) := by
  unfold Trial.Checks
  apply hn.below
  apply hR.prev.upTo
  apply hR.prev.prev.upTo
  apply hR.prev.prev.prev.upTo
  apply hR.prev.prev.prev.prev.upTo
  apply hR.prev.prev.prev.prev.prev.upTo
  exact local_form hn.prev.prev.prev.prev.prev.prev hR.prev.prev.prev.prev.prev.prev.expr
    hs.prev.prev.prev.prev.prev.prev hb.prev.prev.prev.prev.prev.prev
    hl.prev.prev.prev.prev.prev.prev ho.prev.prev.prev.prev.prev.prev
    (current C).prev.prev.prev.prev.prev.expr
    (current C.more).prev.prev.prev.prev.expr
    (current C.more.more).prev.prev.prev.expr
    (current C.more.more.more).prev.prev.expr
    (current C.more.more.more.more).prev.expr
    (current C.more.more.more.more.more)

end PNP.Pure.Tape.TraceBound.Trial

#print axioms PNP.Pure.Tape.TraceBound.Trial.checks_form
