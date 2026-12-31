import PNP.PureContext
import PNP.PureDigit

/-!
# Relating variables in a bounded formula

The logical variables can be aliases for the same position.
Intermediate arithmetic values may exceed the length.
-/

namespace PNP.Pure.Tape.Cursor

variable {A : Type} {C : Ctx A} {f g : A → Nat} {B : ∀ n, Word n → A → Nat → Prop}

theorem Var.le (a : Var C f) (b : Var C g) :
    Holds C (fun _ _ p => f p ≤ g p) := by
  obtain ⟨i,hi,u⟩ := a
  obtain ⟨j,hj,v⟩ := b
  refine Checks.congr (reg_le hi hj) ?_
  intro _ _ e _
  change f (C.get e) ≤ g (C.get e) ↔ e i ≤ e j
  rw [u,v]

theorem Var.eq (a : Var C f) (b : Var C g) :
    Holds C (fun _ _ p => f p = g p) := by
  obtain ⟨i,hi,u⟩ := a
  obtain ⟨j,hj,v⟩ := b
  refine Checks.congr (reg_eq hi hj) ?_
  intro _ _ e _
  change f (C.get e) = g (C.get e) ↔ e i = e j
  rw [u,v]

theorem Var.lt (a : Var C f) (b : Var C g) :
    Holds C (fun _ _ p => f p < g p) :=
  (b.le a).not.congr (fun _ _ _ => ⟨Nat.not_le_of_lt,Nat.lt_of_not_ge⟩)

theorem Var.expr (a : Var C f) : Expr C f := by
  obtain ⟨i,hi,u⟩ := a
  refine ⟨fun e j d le => congrArg f (C.fixed e j d le),?_⟩
  intro l le j hj
  refine Checks.congr (reg_eq (Nat.lt_of_lt_of_le hi le) hj) ?_
  intro _ _ e _
  change f (C.get e) = e j ↔ e i = e j
  rw [u]

theorem Expr.add (a : Expr C f) (b : Expr C g) : Expr C (fun v => f v + g v) :=
  Term.add a b

theorem Expr.mul (a : Expr C f) (b : Expr C g) : Expr C (fun v => f v * g v) :=
  Term.mul a b

theorem Expr.next (a : Expr C f) : Expr C (fun v => f v + 1) :=
  Term.next a

theorem number (C : Ctx A) (i : Nat) : Expr C (fun _ => i) := Term.const _ _

theorem Expr.bit (a : Expr C f) :
    Holds C (fun _ x v => Lift.stream x (f v) = true) := Term.bit a

theorem Expr.endAt (a : Expr C f) : Holds C (fun n _ v => f v = n) := Term.endAt a

theorem Expr.eq (a : Expr C f) (b : Var C g) :
    Holds C (fun _ _ v => f v = g v) := by
  obtain ⟨i,hi,u⟩ := b
  refine Checks.congr (Term.graph a _ (Nat.le_refl _) i hi) ?_
  intro _ _ e _
  change f (C.get e) = g (C.get e) ↔ f (C.get e) = e i
  rw [u]

theorem Var.value (a : Var C f) (d : Nat) : Holds C (fun _ _ v => f v = d) :=
  ((number C d).eq a).congr fun _ _ _ => ⟨Eq.symm,Eq.symm⟩

theorem Expr.le (a : Expr C f) (b : Var C g) :
    Holds C (fun _ _ v => f v ≤ g v) := by
  have cmp := (current C).le b.prev
  refine Checks.congr (Term.place a cmp) ?_
  intro n x e v
  change f (C.get e) ≤ g (C.get e) ↔ f (C.get e) ≤ n ∧
    (C.more.get (write e C.count (f (C.get e)))).2 ≤
      g (C.more.get (write e C.count (f (C.get e)))).1
  rw [C.fresh]
  exact ⟨fun le => ⟨Nat.le_trans le (b.bound v),le⟩,And.right⟩

theorem Var.upTo (a : Var C f)
    (h : Holds C.more (fun n x p => B n x p.1 p.2)) :
    Holds C (fun n x v => ∀ i, i ≤ f v → B n x v i) := by
  have chk := every_pos (C := C) (B := fun n x v i => i ≤ f v → B n x v i)
    (((current C).le a.prev).imp h)
  refine Checks.congr chk ?_
  intro n x e v
  exact ⟨fun all i _ le => all i le,fun ok i le => ok i (Nat.le_trans le (a.bound v)) le⟩

theorem Var.below (a : Var C f)
    (h : Holds C.more (fun n x p => B n x p.1 p.2)) :
    Holds C (fun n x v => ∀ i, i < f v → B n x v i) := by
  have chk := every_pos (C := C) (B := fun n x v i => i < f v → B n x v i)
    (((current C).lt a.prev).imp h)
  refine Checks.congr chk ?_
  intro n x e v
  exact ⟨fun all i _ le => all i le,
    fun ok i lt => ok i (Nat.le_trans (Nat.le_of_lt lt) (a.bound v)) lt⟩

theorem Holds.falseBit {f : ∀ n, Word n → A → Bool}
    (h : Holds C (fun n x v => f n x v = true)) :
    Holds C (fun n x v => f n x v = false) := by
  apply h.not.congr
  intro n x v
  cases f n x v with
  | false => exact ⟨fun _ => Bool.false_ne_true,fun _ => rfl⟩
  | true => exact ⟨fun h => (nomatch h),fun h => (h rfl).elim⟩

end PNP.Pure.Tape.Cursor

#print axioms PNP.Pure.Tape.Cursor.Var.le
#print axioms PNP.Pure.Tape.Cursor.Var.eq
#print axioms PNP.Pure.Tape.Cursor.Var.lt
#print axioms PNP.Pure.Tape.Cursor.Var.expr
#print axioms PNP.Pure.Tape.Cursor.Expr.add
#print axioms PNP.Pure.Tape.Cursor.Expr.mul
#print axioms PNP.Pure.Tape.Cursor.Expr.next
#print axioms PNP.Pure.Tape.Cursor.number
#print axioms PNP.Pure.Tape.Cursor.Expr.bit
#print axioms PNP.Pure.Tape.Cursor.Expr.endAt
#print axioms PNP.Pure.Tape.Cursor.Expr.eq
#print axioms PNP.Pure.Tape.Cursor.Var.value
#print axioms PNP.Pure.Tape.Cursor.Expr.le
#print axioms PNP.Pure.Tape.Cursor.Var.upTo
#print axioms PNP.Pure.Tape.Cursor.Var.below
#print axioms PNP.Pure.Tape.Cursor.Holds.falseBit
