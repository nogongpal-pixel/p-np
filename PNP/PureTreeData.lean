import PNP.PureWide

/-!
# A fixed language and verifier at every width at least n

The guard uses the first padding triple and the last padding tag. A
successful guard certifies that the entire physical prefix is present.
An input with no guard can always use an all-zero certificate.
-/

namespace PNP.Pure.Tape.Tree

open PNP.Pure.Tape.Lift PNP.Pure.Tape.Universal PNP.Pure.Tape.Cursor

variable {N : Nat}

def Gate (z : Word N) (L : Nat) : Prop :=
  Wide.Gap z L ∧ stream z (3*(L+certSize L)+2) = true

def Live : Family := fun N z => ∃ L, L ≤ N ∧ Gate z L

def verifier : Family :=
  fun N z => ∀ L, L ≤ N → Gate z L → Wide.verifier N z

def target (q : Nat → Nat) : Family := fun n x =>
  ∃ y : Word (q n), verifier (n+q n) (append x y)

def F : Family := target id

theorem guard_form {A : Type} {C : Ctx A} {L : A → Nat} (l : Var C L) :
    Holds C (fun _ z x => Gate z (L x)) :=
  (Wide.gap_form l).and (Wide.triple_form (l.expr.add (size_form l.expr)) 2).bit

theorem inner_form {A : Type} (C : Ctx A) : Holds C (fun M z _ => Wide.verifier M z) := by
  unfold Wide.verifier
  apply some_pos
  apply some_pos
  have l := (current C).prev
  have k := current C.more
  exact (Wide.gap_form l).and
    (((l.expr.add (size_form l.expr)).eq k).and (Wide.check_read l k))

theorem live_in_p : InP Live := by
  apply Holds.closed
  unfold Live
  apply some_pos
  exact guard_form (current emptyCtx)

theorem verifier_in_p : InP verifier := by
  apply Holds.closed
  unfold verifier
  apply every_pos
  exact (guard_form (current emptyCtx)).imp (inner_form emptyCtx.more)

theorem live_cases (z : Word N) : Live N z ∨ ¬Live N z := by
  obtain ⟨Q,Γ,M,T,_,test⟩ := live_in_p
  cases answer : M.result z (T N) with
  | false => exact .inr fun h => Bool.false_ne_true (answer.symm.trans ((test N z).2.mp h))
  | true => exact .inl ((test N z).2.mpr answer)

end PNP.Pure.Tape.Tree

#print axioms PNP.Pure.Tape.Tree.guard_form
#print axioms PNP.Pure.Tape.Tree.inner_form
#print axioms PNP.Pure.Tape.Tree.live_in_p
#print axioms PNP.Pure.Tape.Tree.verifier_in_p
#print axioms PNP.Pure.Tape.Tree.live_cases
