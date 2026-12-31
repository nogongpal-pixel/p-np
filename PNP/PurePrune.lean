import PNP.PurePrunePeriod

/-!
# Two certificate lengths already suffice

A single verifier for lengths n and n+2 forces the one-bit extension
condition. Its iteration gives pruning at arbitrary distances.
The verifier guaranteed for all lengths can differ from the original
two-length verifier. The shift 2 is unique among constant shifts
with this implication for every language.
-/

namespace PNP.Pure.Tape.Pruning

open Window

def OneStep (F : Family) := StepAt F 1

def TwoLengths (F : Family) := PairAt F 2

variable {F V : Family} {n : Nat}

theorem regroup_length (n k : Nat) :
    1+(k+((n+1)+k)) = (k+1)+(n+(k+1)) := by
  rw [← Nat.add_assoc 1 k, Nat.add_comm 1 k, Nat.succ_add n k]
  rfl

theorem iterate (h : InP V)
    (at_n : ∀ l (u : Word l), F l u ↔ Replies V u l) (one : OneStep F)
    (x : Word n) (k : Nat) : F n x ↔ Replies V x (k+(n+k)) := by
  induction k generalizing n with
  | zero =>
    rw [Nat.zero_add]
    exact at_n n x
  | succ k ih =>
    rw [← regroup_length n k]
    exact (one n x).trans ((lift_exists fun z => ih (append x z)).trans
      (regroup h x 1 (k+((n+1)+k))).symm)

theorem OneStep.pruned (one : OneStep F) (w : AtWidth F (fun n => n)) : Pruned F := by
  obtain ⟨V, h, at_n⟩ := w
  exact fun _ x k => (iterate h at_n one x k).trans (bridge h at_n x k)

theorem all_lengths_step :
    AllLengths F ↔ AtWidth F (fun n => n) ∧ OneStep F := by
  constructor
  · intro a
    obtain ⟨w, p⟩ := a.necessary
    exact ⟨w, fun n x => p n x 1⟩
  · rintro ⟨w, one⟩
    exact sufficient ⟨w, one.pruned w⟩

theorem two_lengths_iff : TwoLengths F ↔ AllLengths F :=
  (pair_even 1).trans all_lengths_step.symm

theorem unique_offset (d : Nat) :
    (∀ G, PairAt G d → AllLengths G) ↔ d = 2 := by
  constructor
  · intro h
    cases Nat.decEq d 2 with
    | isTrue eq => exact eq
    | isFalse ne =>
      obtain ⟨G, _, pair, fail⟩ := counterexample d ne
      exact (fail (h G pair)).elim
  · intro eq
    subst d
    exact fun _ a => two_lengths_iff.mp a

end PNP.Pure.Tape.Pruning

#print axioms PNP.Pure.Tape.Pruning.regroup_length
#print axioms PNP.Pure.Tape.Pruning.iterate
#print axioms PNP.Pure.Tape.Pruning.OneStep.pruned
#print axioms PNP.Pure.Tape.Pruning.all_lengths_step
#print axioms PNP.Pure.Tape.Pruning.two_lengths_iff
#print axioms PNP.Pure.Tape.Pruning.unique_offset
