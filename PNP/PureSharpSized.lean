import PNP.PureSharpCompare

/-!
# Accounting for a fixed number of linear-cost address tests

Every coefficient multiplies the digit width r+1. Constants and
existing wires are free in the underlying circuit basis.
-/

namespace PNP.Pure.Tape.TraceBound.Sharp

variable {X W : Type} {e : X → Input W} {r a b c aCost : Nat}
  {u v d : X → Bool} {f g : X → Nat}

def Sized (r : Nat) (e : X → Input W) (u : X → Bool) (c : Nat) :=
  Run e u (c*(r+1))

theorem Sized.unpriced (h : Run e u 0) : Sized r e u 0 := by
  unfold Sized
  rw [Nat.zero_mul]
  exact h

theorem Sized.literal (r : Nat) (e : X → Input W) (b : Bool) :
    Sized r e (fun _ => b) 0 := Run.lit _ _

theorem Sized.more (h : Sized r e u a) (le : a ≤ b) : Sized r e u b :=
  Run.weaken h (Nat.mul_le_mul_right _ le)

theorem Sized.agree (h : Sized r e u a) (eq : ∀ x, u x = v x) : Sized r e v a :=
  Run.agree h eq

theorem Sized.gate (op : Bin) (one : Sized r e u a) (two : Sized r e v b) :
    Sized r e (fun x => combine op (u x) (v x)) (a+b+1) := by
  apply Run.weaken (Run.gate op one two)
  rw [Nat.succ_mul,Nat.mul_comm (a+b),Nat.mul_add (r+1) a b,
    Nat.mul_comm (r+1) a,Nat.mul_comm (r+1) b]
  exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le r)) _

theorem Sized.or (one : Sized r e u a) (two : Sized r e v b) :
    Sized r e (fun x => u x || v x) (a+b+1) := Sized.gate .either one two

theorem Sized.and (one : Sized r e u a) (two : Sized r e v b) :
    Sized r e (fun x => u x && v x) (a+b+1) := Sized.gate .both one two

theorem Sized.not (h : Sized r e u a) : Sized r e (fun x => !u x) (a+1) := by
  apply Run.weaken (Run.negate h)
  rw [Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le r)) _

theorem Sized.select {P : X → Prop} [∀ x, Decidable (P x)] (guard : Sized r e d c)
    (one : Sized r e u a) (two : Sized r e v b) (test : ∀ x, d x = true ↔ P x) :
    Sized r e (fun x => if P x then u x else v x) (c+a+1+(c+1+b+1)+1) := by
  apply ((guard.and one).or (guard.not.and two)).agree
  intro x
  if ok : P x then
    rw [ite_eq_left ok,(test x).mpr ok]
    cases u x <;> rfl
  else
    rw [ite_eq_right ok,Bool.eq_false_iff.mpr (fun h => ok ((test x).mp h))]
    rfl

theorem Digits.lt (a : Digits e f (r+1)) (b : Digits e g (r+1)) :
    Sized r e (fun x => decide (f x < g x)) 6 := a.less b

theorem Digits.eq (a : Digits e f (r+1)) (b : Digits e g (r+1)) :
    Sized r e (fun x => f x == g x) 15 :=
  ((a.lt b).not.and (b.lt a).not).agree fun _ => compare_same _ _

theorem Digits.fixed (e : X → Input W) {m w : Nat} (bound : m ≤ top w) :
    Digits e (fun _ => m) w :=
  ⟨fun _ => top_iff.mp bound,fun _ => Run.lit _ _⟩

theorem Digits.half (a : Digits e f (r+1)) :
    Digits e (fun x => Scan.half (f x)) (r+1) :=
  ⟨fun x => Nat.lt_of_lt_of_le (a.tail.1 x)
    (Nat.pow_le_pow_right (Nat.zero_lt_succ _) (Nat.le_succ _)),a.tail.2⟩

theorem Digits.condition (a : Digits e f (r+1)) (b : Digits e g (r+1))
    (one : Sized r e u c) (two : Sized r e v aCost) :
    Sized r e (fun x => if f x < g x then u x else v x)
      (6+c+1+(6+1+aCost+1)+1) :=
  (a.lt b).select one two (P := fun x => f x < g x)
    (fun _ => ⟨of_decide_eq_true,decide_eq_true⟩)

theorem Digits.branch (a : Digits e f (r+1)) (b : Digits e g (r+1))
    (one : Sized r e u c) (two : Sized r e v aCost) :
    Sized r e (fun x => if f x = g x then u x else v x)
      (15+c+1+(15+1+aCost+1)+1) :=
  (a.eq b).select one two (P := fun x => f x = g x) (fun _ => Universal.TableauProof.number)

end PNP.Pure.Tape.TraceBound.Sharp

#print axioms PNP.Pure.Tape.TraceBound.Sharp.Sized.unpriced
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Sized.literal
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Sized.more
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Sized.agree
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Sized.gate
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Sized.or
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Sized.and
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Sized.not
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Sized.select
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Digits.lt
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Digits.eq
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Digits.fixed
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Digits.half
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Digits.condition
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Digits.branch
