import PNP.PureLiftProgram
import PNP.PureEquivalence

/-!
# Removing the input-monotonicity restriction from the target lower bound

The existential hard family need not be increasing. Construct an
increasing family before applying the comparison criteria. Retain the
distinction between negation and actual hard-length witnesses.
-/

namespace PNP.Pure.Tape.Lift

open Cycle

variable {F G : Family} {q : Nat → Nat}

theorem lift_escapes (h : Embeds F G q) (len : Poly q) (hard : Escapes F) :
    Escapes G := by
  intro S size m
  obtain ⟨n, ge, difficult⟩ := hard _ (cost_poly len size) m
  refine ⟨_, Nat.le_trans ge (width_ge n (q n)), ?_⟩
  intro p cost solves
  obtain ⟨r, le, sol⟩ := transfer h n p solves
  exact difficult r (Nat.le_trans le (Nat.add_le_add_right cost n)) sol

theorem increasing_hard (np : InNP F) (hard : ¬Small F) :
    ∃ G, InNP G ∧ (∀ n, Increasing (G n)) ∧ ¬Small G := by
  obtain ⟨G, _, check, mono, len, h⟩ := raise_language np
  exact ⟨G, check, mono, fun small => hard (small_of_lift h len small)⟩

theorem increasing_lengths (np : InNP F) (hard : Escapes F) :
    ∃ G, InNP G ∧ (∀ n, Increasing (G n)) ∧ Escapes G := by
  obtain ⟨G, _, check, mono, len, h⟩ := raise_language np
  exact ⟨G, check, mono, lift_escapes h len hard⟩

theorem path_iff_hard :
    PathWitness ↔ ∃ F, InNP F ∧ Escapes F :=
  path_iff.trans ⟨fun ex => ex.elim fun F hf => ⟨F, hf.1, hf.2.2⟩,
    fun ex => ex.elim fun _ hf => increasing_lengths hf.1 hf.2⟩

theorem negative_iff_hard :
    NegativeWitness ↔ ∃ F, InNP F ∧ ¬Small F :=
  negative_iff.trans ⟨fun ex => ex.elim fun F hf => ⟨F, hf.1, hf.2.2⟩,
    fun ex => ex.elim fun _ hf => increasing_hard hf.1 hf.2⟩

theorem inclusion_iff_blocked :
    (∀ F, InNP F → Small F) ↔
      ∀ G, InNP G → (∀ n, Increasing (G n)) → Blocks G := by
  constructor
  · exact fun all G np mono => (blocks_iff mono (verifier_labels np)).mp (all G np)
  · intro all F np
    obtain ⟨G, _, check, mono, len, h⟩ := raise_language np
    exact small_of_lift h len ((blocks_iff mono (verifier_labels check)).mpr (all G check mono))

theorem hard_implies_separation (hard : ∃ F, InNP F ∧ ¬Small F) : ¬PeqNP :=
  sufficient (negative_iff_hard.mpr hard)

theorem lengths_imply_separation (hard : ∃ F, InNP F ∧ Escapes F) : ¬PeqNP :=
  separation_if_witness (path_iff_hard.mpr hard)

end PNP.Pure.Tape.Lift

#print axioms PNP.Pure.Tape.Lift.lift_escapes
#print axioms PNP.Pure.Tape.Lift.increasing_hard
#print axioms PNP.Pure.Tape.Lift.increasing_lengths
#print axioms PNP.Pure.Tape.Lift.path_iff_hard
#print axioms PNP.Pure.Tape.Lift.negative_iff_hard
#print axioms PNP.Pure.Tape.Lift.inclusion_iff_blocked
#print axioms PNP.Pure.Tape.Lift.hard_implies_separation
#print axioms PNP.Pure.Tape.Lift.lengths_imply_separation
