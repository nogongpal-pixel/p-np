import PNP.PureCircuit

/-!
# Directed comparisons on finite samples

The laws use integer multiplicities. A trace records every local comparison
and every marked transition. Its target predicate is independent of any
circuit representation. The final bound works for every circuit that
computes that predicate and fits the test budget.
-/

namespace PNP.Pure

variable {W : Type}

abbrev Batch (W : Type) := List (Input W)

def hits {W : Type} : Batch W → (Input W → Bool) → Nat
  | [], _ => 0
  | x :: xs, g => hits xs g + bit (g x)

def Fits (s : Nat) (g : Input W → Bool) :=
  ∃ a, a ≤ s ∧ Test a (fun x => g x = true)

def Within (s : Nat) (A B : Batch W) (e : Nat) :=
  ∀ g, Fits s g → hits A g ≤ hits B g + e

inductive Trace (s : Nat) (f : Input W → Prop) (A : Batch W) : Batch W → Nat → Nat → Prop where
  | start : Trace s f A A 0 0
  | move {B C : Batch W} {k loss e : Nat} :
      Trace s f A B k loss → Within s B C e → Trace s f A C k (loss + e)
  | drop {B C : Batch W} {k loss e : Nat} :
      Trace s f A B k loss → Within s B C e →
      (∀ x ∈ B, f x) → (∀ x ∈ C, ¬f x) →
      Trace s f A C (k + 1) (loss + e)

variable {s k loss e n : Nat} {A B : Batch W} {f : Input W → Prop}

theorem bit_le (u v : Bool) (h : u = true → v = true) : bit u ≤ bit v :=
  match u with
  | false => Nat.zero_le _
  | true => (h rfl).symm ▸ Nat.le_refl (bit true)

theorem hits_le {g h : Input W → Bool} (A : Batch W)
    (imp : ∀ v ∈ A, g v = true → h v = true) : hits A g ≤ hits A h := by
  induction A with
  | nil => exact Nat.le_refl _
  | cons v vs ih =>
    exact Nat.add_le_add (ih fun x hx => imp x (.tail v hx))
      (bit_le _ _ (imp v (.head _)))

theorem hits_all {g : Input W → Bool} (A : Batch W)
    (all : ∀ v, g v = true) : hits A g = A.length := by
  induction A with
  | nil => rfl
  | cons x xs ih => exact congr (congrArg Nat.add ih) (congrArg bit (all x))

theorem hits_none {g : Input W → Bool} (A : Batch W)
    (none : ∀ v, g v = true → False) : hits A g = 0 := by
  induction A with
  | nil => rfl
  | cons x xs ih =>
    exact congr (congrArg Nat.add ih) (congrArg bit (Bool.eq_false_iff.mpr (none x)))

theorem charge {a x y : Nat} (start : a ≤ x + loss) (step : x ≤ y + e) :
    a ≤ y + (loss + e) :=
  have base := Nat.le_trans start (Nat.add_le_add_right step loss)
  have eq := (Nat.add_assoc y e loss).trans (congrArg (Nat.add y) (Nat.add_comm e loss))
  Nat.le_trans base (Nat.le_of_eq eq)

theorem truth (P : Prop) [Decidable P] : decide P = true ↔ P :=
  ⟨of_decide_eq_true, fun h => decide_eq_true h⟩

def upper (p : Program W) (k : Nat) (x : Input W) :=
  decide (k ≤ rank p x)

def strict (p : Program W) (k : Nat) (x : Input W) :=
  decide (k+k < code p x)

theorem upper_fits (p : Program W) (h : p.size ≤ s) (k : Nat) : Fits s (upper p k) :=
  ⟨_, h, (rank_test p k).agree fun _ => (truth _).symm⟩

theorem strict_fits (p : Program W) (h : p.size ≤ s) (k : Nat) : Fits s (strict p k) :=
  ⟨_, h, (cut_test p (k+k)).agree fun _ => (truth _).symm⟩

theorem yes_cut (p : Program W) (k : Nat) (v : Input W)
    (yes : output p v = true) (hit : upper p k v = true) : strict p k v = true :=
  (truth (k+k < code p v)).mpr
    ((even_cmp k _ (output p v)).mp (.inr ⟨(truth _).mp hit, .inr yes⟩))

theorem no_cut (p : Program W) (k : Nat) (v : Input W)
    (no : output p v = true → False) (hit : strict p k v = true) : upper p (k+1) v = true :=
  have cmp := (even_cmp k (rank p v) (output p v)).mpr ((truth _).mp hit)
  (truth _).mpr (cmp.elim id (fun tie =>
    False.elim (tie.2.elim (fun e => nomatch e) no)))

theorem reach (p : Program W) (cost : p.size ≤ s) (computes : ∀ v, f v ↔ output p v = true)
    (trace : Trace s f A B k loss) :
    A.length ≤ hits B (upper p k) + loss := by
  induction trace with
  | start =>
    exact Nat.le_of_eq (hits_all (g := upper p 0) A
      (fun _ => (truth _).mpr (Nat.zero_le _))).symm
  | @move B C k loss e _ step ih =>
    exact charge ih (step _ (upper_fits p cost k))
  | @drop B C k loss e _ step yes no ih =>
    have left : hits B (upper p k) ≤ hits B (strict p k) :=
      hits_le B fun x hx => yes_cut p k x ((computes x).mp (yes x hx))
    have right : hits C (strict p k) ≤ hits C (upper p (k+1)) :=
      hits_le C fun x hx => no_cut p k x fun h => no x hx ((computes x).mpr h)
    exact charge ih (Nat.le_trans left (Nat.le_trans (step _ (strict_fits p cost k))
      (Nat.add_le_add_right right e)))

/-- Integral moving-threshold bound. The circuit is an arbitrary shared program. -/
theorem lower_bound (p : Program W) (cost : p.size ≤ s)
    (computes : ∀ v, f v ↔ output p v = true)
    (trace : Trace s f A B k loss) (small : loss < A.length) : k < 2 ^ p.negs :=
  Nat.lt_of_not_ge fun large =>
    have empty := hits_none (g := upper p k) B fun v hit =>
      Nat.not_le_of_lt (rank_bound p v) (Nat.le_trans large ((truth _).mp hit))
    have bad : A.length ≤ 0 + loss :=
      Nat.le_trans (reach p cost computes trace) (Nat.add_le_add_right (Nat.le_of_eq empty) _)
    Nat.not_le_of_lt small (Nat.le_trans bad (Nat.le_of_eq (Nat.zero_add loss)))

end PNP.Pure

#print axioms PNP.Pure.reach
#print axioms PNP.Pure.lower_bound
