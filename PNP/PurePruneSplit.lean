import PNP.PureConstant

/-!
# Changing the split point of an unlabeled word

The two lengths are supplied to the existential statement. Only the
concatenated word reaches the verifier. Moving a block from certificate
to input does not change what the verifier reads.
-/

namespace PNP.Pure.Tape.Pruning

open Window Constant

def Pruned (F : Family) :=
  ∀ n (x : Word n) k, F n x ↔ ∃ z : Word k, F (n+k) (append x z)

def AllLengths (F : Family) :=
  ∃ V, InP V ∧ ∀ n (x : Word n) m, n ≤ m →
    (F n x ↔ ∃ y : Word m, V (n+m) (append x y))

def Replies (V : Family) {n : Nat} (x : Word n) (m : Nat) :=
  ∃ y : Word m, V (n+m) (append x y)

variable {F V : Family} {n : Nat}

theorem lift_exists {A : Type} {P Q : A → Prop} (h : ∀ a, P a ↔ Q a) :
    (∃ a, P a) ↔ ∃ a, Q a :=
  ⟨fun p => p.elim fun a pa => ⟨a, (h a).mp pa⟩,
    fun q => q.elim fun a qa => ⟨a, (h a).mpr qa⟩⟩

theorem regroup (h : InP V) (x : Word n) (k m : Nat) :
    Replies V x (k+m) ↔ ∃ z : Word k, Replies V (append x z) m := by
  induction m generalizing V with
  | zero =>
    exact lift_exists fun _ =>
      ⟨fun yes => ⟨fun _ => false, yes⟩, fun yes => yes.elim fun _ p => p⟩
  | succ m ih =>
    exact (delete_last h x (k+m)).trans ((ih (eitherLast_p h)).trans
      (lift_exists fun z => (delete_last h (append x z) m).symm))

theorem bridge (h : InP V)
    (at_n : ∀ l (u : Word l), F l u ↔ Replies V u l) (x : Word n) (k : Nat) :
    Replies V x (k+(n+k)) ↔ ∃ z : Word k, F (n+k) (append x z) :=
  (regroup h x k (n+k)).trans (lift_exists fun z => (at_n _ (append x z)).symm)

theorem AllLengths.necessary (a : AllLengths F) :
    AtWidth F (fun n => n) ∧ Pruned F := by
  obtain ⟨V, h, spec⟩ := a
  have at_n : ∀ n (x : Word n), F n x ↔ Replies V x n :=
    fun n x => spec n x n (Nat.le_refl _)
  refine ⟨⟨V, h, at_n⟩, ?_⟩
  intro n x k
  have enough := Nat.le_trans (Nat.le_add_right n k) (Nat.le_add_left (n+k) k)
  exact (spec n x _ enough).trans (bridge h at_n x k)

end PNP.Pure.Tape.Pruning

#print axioms PNP.Pure.Tape.Pruning.lift_exists
#print axioms PNP.Pure.Tape.Pruning.regroup
#print axioms PNP.Pure.Tape.Pruning.bridge
#print axioms PNP.Pure.Tape.Pruning.AllLengths.necessary
