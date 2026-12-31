import PNP.PureBinaryChecks

/-!
# Local certification of the small-index table

Row zero and the adjacent pairs determine all n+n+1 values. The pairs
are split into two groups of n. This avoids requiring n+n to fit in an
input register, even when the table supplied for testing is incomplete.
-/

namespace PNP.Pure.Tape.TraceBound.Binary

open PNP.Pure.Tape.Cursor

variable {M t n q : Nat} {z : Word M}

def Step (z : Word M) (t n q : Nat) : Prop :=
  Next z n (slot t n q) (slot t n (q+1))

theorem good_step (h : Good z t n) (lt : q < n+n) : Step z t n q :=
  (congrArg Nat.succ (h q (Nat.le_of_lt lt))).trans (h (q+1) lt).symm

theorem good_iff :
    Good z t n ↔ value (a z (slot t n 0) n) = 0 ∧
      ∀ k, k < n → Step z t n k ∧ Step z t n (n+k) := by
  constructor
  · intro h
    exact ⟨h 0 (Nat.zero_le _),fun k hk => ⟨good_step h (Nat.lt_add_right _ hk),
      good_step h (Nat.add_lt_add_left hk _)⟩⟩
  · rintro ⟨first,pairs⟩ q le
    induction q with
    | zero => exact first
    | succ q ih =>
      have step : Step z t n q := by
        rcases Nat.lt_or_ge q n with low | high
        · exact (pairs _ low).1
        · obtain ⟨k,rfl⟩ := difference high
          exact (pairs k (Nat.lt_of_add_lt_add_left le)).2
      exact Eq.trans (Eq.symm step) (congrArg Nat.succ (ih (Nat.le_of_succ_le le)))

variable {A : Type} {C : Ctx A} {t n q : A → Nat}

theorem step_holds (ht : Expr C t) (hn : Var C n) (hq : Expr C q) :
    Holds C (fun _ z x => Step z (t x) (n x) (q x)) :=
  next_holds hn (slot_expr ht hn.expr hq) (slot_expr ht hn.expr hq.next)

theorem good_holds (ht : Expr C t) (hn : Var C n) :
    Holds C (fun _ z x => Good z (t x) (n x)) := by
  refine Holds.congr ?_ (fun _ _ _ => good_iff)
  refine (zero_holds hn (slot_expr ht hn.expr (Cursor.number C 0))).and ?_
  apply hn.below
  exact (step_holds ht.prev hn.prev (current C).expr).and
    (step_holds ht.prev hn.prev (hn.expr.prev.add (current C).expr))

end PNP.Pure.Tape.TraceBound.Binary

#print axioms PNP.Pure.Tape.TraceBound.Binary.good_step
#print axioms PNP.Pure.Tape.TraceBound.Binary.good_iff
#print axioms PNP.Pure.Tape.TraceBound.Binary.step_holds
#print axioms PNP.Pure.Tape.TraceBound.Binary.good_holds
