import PNP.PureTestForm

/-!
# Shape, field boundaries and a unique circuit budget

Every marker used to recover n, s or R is in the original word.
The gate records lie in the first certificate block. Thus these
parameters and the circuit description are the same for all replies.
-/

namespace PNP.Pure.Tape.TraceBound.Test

open Universal Lift

variable {N A U n s R : Nat} {z : Word N} {w : Word A} {x : Word n}

variable {m i j B : Nat} {v : Word B}

def Front (w : Word A) (z : Word N) := ∀ i, i < A → stream z i = stream w i

theorem initial (w : Word A) (f : Word U) (y : Word N) :
    Front w (append (append w f) y) :=
  fun _ hi => (stream_left _ _ (Nat.lt_add_right _ hi)).trans (stream_left _ _ hi)

theorem Shape.sizes (a : Shape z A n s R) : n ≤ A ∧ s ≤ A ∧ R ≤ n := by
  have full : n+n+s ≤ A := Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
    (Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 1 ≤ 3)) (Nat.le_of_eq a.2.1.symm))
  exact ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) full),
    Nat.le_trans (Nat.le_add_left _ _) full,Nat.le_trans (Nat.le_succ _)
      (Nat.le_trans (head_long _) a.2.2.2.2.1)⟩

theorem Shape.tag (a : Shape z A n s R) (le : i ≤ n+n) : 3*i+2 < A :=
  full_tag (Nat.le_of_eq a.2.1.symm) (Nat.lt_of_le_of_lt le (Nat.lt_add_of_pos_right a.1))

theorem Shape.letter (a : Shape z A n s R) (le : i ≤ n) : 3*i+1 < A :=
  Nat.le_of_succ_le (a.tag (Nat.le_trans le (Nat.le_add_right _ _)))

theorem Shape.transfer (a : Shape z A n s R)
    (same : ∀ i, i < A → stream v i = stream z i) : Shape v A n s R := by
  have gap := a.2.2.1
  have leader := a.2.2.2.2.2
  have low := a.sizes.2.2
  exact ⟨a.1,a.2.1,
    ⟨(same _ (a.tag (Nat.le_refl _))).trans gap.1,
      fun _ hi => (same _ (a.tag (Nat.le_of_lt hi))).trans (gap.2 _ hi)⟩,
    a.2.2.2.1,a.2.2.2.2.1,(same _ (a.letter low)).trans leader.1,
    fun _ hi => (same _ (a.letter (Nat.le_trans (Nat.le_of_lt hi) low))).trans
      (leader.2 _ hi)⟩

theorem Shape.unique (a : Shape z A n s R) (b : Shape z A m i j) :
    n = m ∧ s = i ∧ R = j := by
  have eq := double_inj (gap_equal a.2.2.1 b.2.2.1)
  subst m
  have h := a.2.2.2.2.2
  have h' := b.2.2.2.2.2
  exact ⟨rfl,width_inj (a.2.1.symm.trans b.2.1),
    Nat.le_antisymm
      (Nat.le_of_not_lt fun lt => Bool.false_ne_true (h'.1.symm.trans (h.2 _ lt)))
      (Nat.le_of_not_lt fun lt => Bool.false_ne_true (h.1.symm.trans (h'.2 _ lt)))⟩

def source (w : Word A) (n : Nat) : Word n := fun j => stream w (3*j.val+1)

theorem copied (w : Word A) (n : Nat) : Echo w (source w n) :=
  fun _ hi => (in_word (source w n) hi).symm

theorem Shape.kept (a : Shape w A n s R) (h : Echo w x) (pre : Front w z) : Echo z x :=
  fun _ hi => (pre _ (a.letter (Nat.le_of_lt hi))).trans (h _ hi)

theorem leader_iff (head : headSize R ≤ n) (h : Echo w x) :
    Leader w R ↔ HeaderOK x R := by
  have lt : R < n := Nat.le_trans (head_long R) head
  exact ⟨fun a =>
    ⟨(h _ lt).symm.trans a.1,fun _ hi =>
      (h _ (Nat.lt_trans hi lt)).symm.trans (a.2 _ hi)⟩,fun b =>
    ⟨(h _ lt).trans b.1,fun _ hi => (h _ (Nat.lt_trans hi lt)).trans (b.2 _ hi)⟩⟩

end PNP.Pure.Tape.TraceBound.Test

#print axioms PNP.Pure.Tape.TraceBound.Test.initial
#print axioms PNP.Pure.Tape.TraceBound.Test.Shape.sizes
#print axioms PNP.Pure.Tape.TraceBound.Test.Shape.tag
#print axioms PNP.Pure.Tape.TraceBound.Test.Shape.letter
#print axioms PNP.Pure.Tape.TraceBound.Test.Shape.transfer
#print axioms PNP.Pure.Tape.TraceBound.Test.Shape.unique
#print axioms PNP.Pure.Tape.TraceBound.Test.copied
#print axioms PNP.Pure.Tape.TraceBound.Test.Shape.kept
#print axioms PNP.Pure.Tape.TraceBound.Test.leader_iff
