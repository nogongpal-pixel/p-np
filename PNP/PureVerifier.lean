import PNP.PureTime

/-!
# Certificate verification and the precise outstanding hypothesis

A polynomial determines the certificate length in advance. The verifier
is a single fixed polynomial-time decider on the input followed by that
certificate. The final theorem is conditional on the existence of a
specific witness family. No such family is postulated.
-/

namespace PNP.Pure.Tape

variable {n m : Nat}

def last (n : Nat) : Fin (n+1) := ⟨n, Nat.lt_succ_self n⟩

def initWord (x : Word (n+1)) : Word n :=
  fun i => x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩

def snoc (x : Word n) (b : Bool) : Word (n+1) :=
  fun i => if h : i.val < n then x ⟨i.val,h⟩ else b

def append (x : Word n) : {m : Nat} → Word m → Word (n+m)
  | 0, _ => x
  | m+1, y => snoc (append x (initWord y)) (y (last m))

theorem snoc_start (x : Word n) (b : Bool) (j : Nat) (h : j < n) :
    snoc x b ⟨j, Nat.lt_succ_of_lt h⟩ = x ⟨j,h⟩ :=
  dite_eq_left h

theorem snoc_end (x : Word n) (b : Bool) : snoc x b (last n) = b :=
  dite_eq_right (Nat.lt_irrefl n)

theorem append_left (x : Word n) (y : Word m) (i : Fin n) :
    append x y ⟨i.val, Nat.lt_add_right m i.isLt⟩ = x i := by
  induction m with
  | zero => rfl
  | succ m ih =>
    exact (snoc_start (append x (initWord y)) (y (last m)) i.val
      (Nat.lt_add_right m i.isLt)).trans (ih (initWord y))

theorem append_right (x : Word n) (y : Word m) (j : Nat) (h : j < m) :
    append x y ⟨n+j, Nat.add_lt_add_left h n⟩ = y ⟨j,h⟩ := by
  induction m with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ m ih =>
    exact (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h)).elim
      (fun lt => (snoc_start (append x (initWord y)) (y (last m)) (n+j)
        (Nat.add_lt_add_left lt n)).trans (ih (initWord y) lt))
      (fun eq => by
        subst j
        exact snoc_end (append x (initWord y)) (y (last m)))

theorem lengths_increase {p : Nat → Nat} (hp : Poly p) (le : n ≤ m) :
    p n ≤ p m := by
  induction hp with
  | constant _ => exact Nat.le_refl _
  | variableN => exact le
  | add _ _ ih ih' => exact Nat.add_le_add ih ih'
  | mul _ _ ih ih' => exact Nat.mul_le_mul ih ih'

theorem split_unique {p : Nat → Nat} (hp : Poly p) (eq : n + p n = m + p m) :
    n = m :=
  have strict : ∀ i j, i < j → i + p i < j + p j :=
    fun _ _ lt => Nat.lt_of_lt_of_le (Nat.add_lt_add_right lt _)
      (Nat.add_le_add_left (lengths_increase hp (Nat.le_of_lt lt)) _)
  Nat.le_antisymm
    (Nat.le_of_not_lt fun lt => Nat.ne_of_lt (strict _ _ lt) eq.symm)
    (Nat.le_of_not_lt fun lt => Nat.ne_of_lt (strict _ _ lt) eq)

def InNP (F : Family) :=
  ∃ (V : Family) (p : Nat → Nat), InP V ∧ Poly p ∧
    ∀ n (x : Word n), F n x ↔ ∃ y : Word (p n), V (n + p n) (append x y)

def PeqNP := ∀ F : Family, InP F ↔ InNP F

theorem p_subset_np {F : Family} (h : InP F) : InNP F :=
  ⟨F, fun _ => 0, h, .constant 0, fun _ _ =>
    ⟨fun yes => ⟨fun _ => false, yes⟩, fun cert => cert.elim fun _ yes => yes⟩⟩

/-- This existence statement is the missing premise. -/
def PathWitness :=
  ∃ F : Family, InNP F ∧ (∀ n, Increasing (F n)) ∧ Long F

theorem witness_consequences (h : PathWitness) :
    ∃ F : Family, InNP F ∧ ¬Small F ∧ ¬InP F :=
  h.elim fun F hf =>
    ⟨F, hf.1, no_polynomial_family hf.2.1 hf.2.2, excludes_p hf.2.1 hf.2.2⟩

/-- Conditional implication only. -/
theorem separation_if_witness (h : PathWitness) : ¬ PeqNP :=
  fun eq => (witness_consequences h).elim fun F proof => proof.2.2 ((eq F).mpr proof.1)

end PNP.Pure.Tape

#print axioms PNP.Pure.Tape.append_left
#print axioms PNP.Pure.Tape.append_right
#print axioms PNP.Pure.Tape.split_unique
#print axioms PNP.Pure.Tape.p_subset_np
#print axioms PNP.Pure.Tape.witness_consequences
#print axioms PNP.Pure.Tape.separation_if_witness
