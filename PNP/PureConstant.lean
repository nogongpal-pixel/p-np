import PNP.PureConstantUnion
import PNP.PureBranchTrim
import PNP.PureLimitFixed

/-!
# A constant change of witness width

The verifier for a width q(n)+1 can be replaced by the disjunction of
the two verifiers obtained by fixing the last bit. In the other direction
the verifier can discard the last bit. Both constructions are uniform
in the input length. Iteration is for an externally fixed constant.
-/

namespace PNP.Pure.Tape.Constant

open Branch Window

variable {F V : Family} {n m : Nat}

def eitherLast (V : Family) : Family :=
  fun n x => ∃ b, V (n+1) (snoc x b)

theorem snoc_in_p (h : InP V) (b : Bool) :
    InP (fun n x => V (n+1) (snoc x b)) :=
  Limit.suffix_in_p h (Poly.constant 1) b

theorem eitherLast_p (h : InP V) : InP (eitherLast V) := by
  refine Branch.transfer (union_p (snoc_in_p h false) (snoc_in_p h true)) ?_
  intro n x
  constructor
  · rintro ⟨b, a⟩
    cases b with
    | false => exact Or.inl a
    | true => exact Or.inr a
  · intro a
    exact a.elim (fun b => ⟨false, b⟩) (fun b => ⟨true, b⟩)

theorem snoc_append (x : Word n) (y : Word m) (b : Bool) :
    Same (append x (snoc y b)) (snoc (append x y) b) := by
  have same : Same (initWord (snoc y b)) y := fun i => snoc_start y b _ i.isLt
  exact same_snoc (same_append (fun _ => rfl) same) (snoc_end y b)

theorem trim_snoc (x : Word n) (b : Bool) : Same (short (snoc x b)) x :=
  fun i => (Lift.in_word (snoc x b) (Nat.lt_succ_of_lt i.isLt)).trans
    (snoc_start x b _ i.isLt)

theorem delete_last (h : InP V) (x : Word n) (m : Nat) :
    (∃ y : Word (m+1), V (n+(m+1)) (append x y)) ↔
      ∃ y : Word m, eitherLast V (n+m) (append x y) := by
  constructor
  · rintro ⟨z, a⟩
    exact ⟨initWord z, z (last m), a⟩
  · rintro ⟨y, b, a⟩
    exact ⟨snoc y b, (agrees h (snoc_append x y b)).mpr a⟩

theorem add_last (h : InP V) (x : Word n) (m : Nat) :
    (∃ y : Word m, V (n+m) (append x y)) ↔
      ∃ y : Word (m+1), trimmed V (n+(m+1)) (append x y) := by
  constructor
  · rintro ⟨y, a⟩
    have same : Same (short (append x (snoc y false))) (append x y) := by
      intro i
      exact (Lift.in_word (append x (snoc y false)) (Nat.lt_succ_of_lt i.isLt)).trans
        ((snoc_append x y false ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).trans
          (snoc_start (append x y) false _ i.isLt))
    exact ⟨snoc y false, (agrees h same).mpr a⟩
  · rintro ⟨y, a⟩
    exact ⟨initWord y, (agrees h (trim_snoc (append x (initWord y)) (y (last m)))).mp a⟩

theorem at_succ (q : Nat → Nat) : AtWidth F (fun n => q n + 1) ↔ AtWidth F q := by
  constructor
  · rintro ⟨V, h, spec⟩
    exact ⟨eitherLast V, eitherLast_p h, fun n x => (spec n x).trans (delete_last h x (q n))⟩
  · rintro ⟨V, h, spec⟩
    exact ⟨trimmed V, Edit.trimmed_p h, fun n x => (spec n x).trans (add_last h x (q n))⟩

theorem at_plus (q : Nat → Nat) (c : Nat) :
    AtWidth F (fun n => q n + c) ↔ AtWidth F q := by
  induction c with
  | zero => exact Iff.rfl
  | succ c ih => exact (at_succ (fun n => q n + c)).trans ih

theorem at_constant {F : Family} (c : Nat) :
    Window.AtWidth F (fun _ => c) ↔ InP F := by
  induction c with
  | zero => exact Window.at_zero
  | succ c ih => exact (at_succ (fun _ => c)).trans ih

end PNP.Pure.Tape.Constant

#print axioms PNP.Pure.Tape.Constant.snoc_in_p
#print axioms PNP.Pure.Tape.Constant.eitherLast_p
#print axioms PNP.Pure.Tape.Constant.snoc_append
#print axioms PNP.Pure.Tape.Constant.trim_snoc
#print axioms PNP.Pure.Tape.Constant.delete_last
#print axioms PNP.Pure.Tape.Constant.add_last
#print axioms PNP.Pure.Tape.Constant.at_succ
#print axioms PNP.Pure.Tape.Constant.at_plus
#print axioms PNP.Pure.Tape.Constant.at_constant
