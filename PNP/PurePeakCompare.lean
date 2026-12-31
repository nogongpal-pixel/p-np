import PNP.PurePeakBlocks

/-!
# Bounded existential quantification over a register length
-/

namespace PNP.Pure.Tape.Peak

open TraceBound Universal Lift

variable {N n m s t i j k a b : Nat}

open Cursor
variable {A : Type} {C : Ctx A} {f g h : A → Nat} {B : ∀ n, Word n → A → Nat → Prop}


theorem someBelow (a : Var C f) (h : Holds C.more (fun n x p => B n x p.1 p.2)) :
    Holds C (fun n x v => ∃ i, i < f v ∧ B n x v i) := by
  have chk := some_pos (C := C) (B := fun n x v i => i < f v ∧ B n x v i)
    (((current C).lt a.prev).and h)
  refine Checks.congr chk ?_
  intro n x e v
  exact ⟨fun ok => ok.elim fun i yes =>
    ⟨i,Nat.le_trans (Nat.le_of_lt yes.1) (a.bound v),yes⟩,
    fun all => all.elim fun i yes => ⟨i,yes.2⟩⟩

theorem someAtMost (a : Var C f) (h : Holds C.more (fun n x p => B n x p.1 p.2)) :
    Holds C (fun n x v => ∃ i, i ≤ f v ∧ B n x v i) := by
  have chk := some_pos (C := C) (B := fun n x v i => i ≤ f v ∧ B n x v i)
    (((current C).le a.prev).and h)
  refine Checks.congr chk ?_
  intro n x e v
  exact ⟨fun ok => ok.elim fun i yes =>
    ⟨i,Nat.le_trans yes.1 (a.bound v),yes⟩,
    fun all => all.elim fun i yes => ⟨i,yes.2⟩⟩

theorem before_form (size : Var C h) (left : Expr C f) (right : Expr C g) :
    Holds C (fun _ z v => Before (h v) (Gate.field z (f v)) (Gate.field z (g v))) := by
  unfold Before
  apply someBelow size
  have i := current C
  refine (left.prev.add i.expr).bit.falseBit.and ((right.prev.add i.expr).bit.and ?_)
  apply i.below
  have j := (current C.more).expr
  exact Gate.same_holds (left.prev.prev.add j).bit (right.prev.prev.add j).bit

def First (z : Word N) (b s : Nat) :=
  stream z (b+s) = true ∧ ∀ i, i < s → stream z (b+i) = false

theorem First.unique {z : Word N} (u : First z b s) (v : First z b t) : s = t :=
  Nat.le_antisymm
    (Nat.le_of_not_lt fun lt => Bool.false_ne_true ((u.2 _ lt).symm.trans v.1))
    (Nat.le_of_not_lt fun lt => Bool.false_ne_true ((v.2 _ lt).symm.trans u.1))

theorem first_form (base : Expr C f) (atPos : Var C g) :
    Holds C (fun _ z v => First z (f v) (g v)) := by
  refine (base.add atPos.expr).bit.and ?_
  apply atPos.below
  exact (base.prev.add (current C).expr).bit.falseBit

end PNP.Pure.Tape.Peak

#print axioms PNP.Pure.Tape.Peak.someBelow
#print axioms PNP.Pure.Tape.Peak.someAtMost
#print axioms PNP.Pure.Tape.Peak.before_form
#print axioms PNP.Pure.Tape.Peak.First.unique
#print axioms PNP.Pure.Tape.Peak.first_form
