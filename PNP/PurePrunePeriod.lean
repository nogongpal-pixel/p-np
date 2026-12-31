import PNP.PurePrunePair

/-!
# Periodic examples for even differences

For any k the language of lengths that are multiples of k can be
verified with the same verifier at widths n and n+2k. When k differs
from one it accepts the empty word and rejects every one-bit word.
The case k = 0 uses the convention that only zero is a multiple of zero.
-/

namespace PNP.Pure.Tape.Pruning

open Window Cursor

def progression (k : Nat) : Family := fun n _ => ∃ j, k*j = n

def doubled (k : Nat) : Family := fun n _ => ∃ j, j ≤ n ∧ k*j + k*j = n

variable {k n : Nat}

theorem bounded_factor (hit : ∃ j, k*j = n) : ∃ j, j ≤ n ∧ k*j = n := by
  obtain ⟨j, rfl⟩ := hit
  cases k with
  | zero => exact ⟨0, Nat.zero_le _, (Nat.zero_mul j).symm⟩
  | succ k =>
    have lo := Nat.mul_le_mul_right j (Nat.succ_le_succ (Nat.zero_le k))
    exact ⟨j, Nat.le_trans (Nat.le_of_eq (Nat.one_mul j).symm) lo, rfl⟩

theorem progression_p (k : Nat) : InP (progression k) := by
  apply Holds.closed
  refine Holds.congr (P := fun n _ _ => ∃ j, j ≤ n ∧ k*j = n) ?_ ?_
  · apply some_pos
    exact ((Cursor.number emptyCtx.more k).mul (current emptyCtx).expr).endAt
  · intro n x a
    exact ⟨bounded_factor, fun p => p.elim fun j h => ⟨j, h.2⟩⟩

theorem doubled_p (k : Nat) : InP (doubled k) := by
  apply Holds.closed
  unfold doubled
  apply some_pos
  have v := (Cursor.number emptyCtx.more k).mul (current emptyCtx).expr
  exact (v.add v).endAt

theorem equal_halves {a b : Nat} (eq : a+a = b+b) : a = b := by
  cases Nat.lt_trichotomy a b with
  | inl lt => exact (Nat.ne_of_lt (Nat.add_lt_add lt lt) eq).elim
  | inr e => exact e.elim id (fun lt => (Nat.ne_of_gt (Nat.add_lt_add lt lt) eq).elim)

theorem progression_width (k : Nat) : AtWidth (progression k) (fun n => n) := by
  refine ⟨doubled k, doubled_p k, ?_⟩
  intro n x
  constructor
  · intro hit
    obtain ⟨j, low, eq⟩ := bounded_factor hit
    exact ⟨fun _ => false, j, Nat.le_trans low (Nat.le_add_right _ _), congrArg (fun a => a+a) eq⟩
  · rintro ⟨_, j, _, eq⟩
    exact ⟨j, equal_halves eq⟩

theorem progression_step (k : Nat) : StepAt (progression k) k := by
  intro n x
  constructor
  · rintro ⟨j, eq⟩
    exact ⟨fun _ => false, j+1, (Nat.mul_succ k j).trans (congrArg (fun a => a+k) eq)⟩
  · rintro ⟨_, j, eq⟩
    cases j with
    | zero =>
      exact ⟨0, Nat.le_antisymm (Nat.zero_le _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq eq.symm))⟩
    | succ j =>
      have same := (Nat.mul_succ k j).symm.trans eq
      refine ⟨j, ?_⟩
      cases Nat.lt_trichotomy (k*j) n with
      | inl lt => exact (Nat.ne_of_lt (Nat.add_lt_add_right lt k) same).elim
      | inr e => exact e.elim id (fun lt => (Nat.ne_of_gt (Nat.add_lt_add_right lt k) same).elim)

theorem progression_pair (k : Nat) : PairAt (progression k) (k+k) :=
  (pair_even k).mpr ⟨progression_width k, progression_step k⟩

theorem progression_all (a : AllLengths (progression k)) : k = 1 := by
  obtain ⟨_, p⟩ := a.necessary
  obtain ⟨_, j, eq⟩ := (p 0 (fun _ => false) 1).mp ⟨0, rfl⟩
  have one : k*j = 1 := eq
  cases j with
  | zero => exact (Nat.ne_of_lt (Nat.zero_lt_succ 0) one).elim
  | succ j =>
    have low := Nat.le_add_left k (k*j)
    have high : k ≤ 1 := Nat.le_trans low (Nat.le_of_eq one)
    cases k with
    | zero => exact (Nat.ne_of_lt (Nat.zero_lt_succ 0) ((Nat.zero_mul _).symm.trans one)).elim
    | succ k => exact Nat.le_antisymm high (Nat.succ_le_succ (Nat.zero_le _))

theorem counterexample (d : Nat) (away : d ≠ 2) :
    ∃ F, InP F ∧ PairAt F d ∧ ¬AllLengths F := by
  obtain ⟨k, e⟩ := lengths (Nat.zero_le d)
  rw [Nat.zero_add] at e
  cases e with
  | inl eq =>
    subst d
    exact ⟨_, progression_p k, progression_pair k,
      fun a => away (congrArg (fun t => t+t) (progression_all a))⟩
  | inr eq =>
    subst d
    exact ⟨_, root_p, odd_insufficient k⟩

end PNP.Pure.Tape.Pruning

#print axioms PNP.Pure.Tape.Pruning.bounded_factor
#print axioms PNP.Pure.Tape.Pruning.progression_p
#print axioms PNP.Pure.Tape.Pruning.doubled_p
#print axioms PNP.Pure.Tape.Pruning.equal_halves
#print axioms PNP.Pure.Tape.Pruning.progression_width
#print axioms PNP.Pure.Tape.Pruning.progression_step
#print axioms PNP.Pure.Tape.Pruning.progression_pair
#print axioms PNP.Pure.Tape.Pruning.progression_all
#print axioms PNP.Pure.Tape.Pruning.counterexample
