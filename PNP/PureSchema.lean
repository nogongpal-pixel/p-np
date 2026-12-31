import PNP.PureSchemaPack
import PNP.PureSchemaExample

/-!
# Distinct languages with the same completeness implications

The original check accepts an ill-formed header at length three.
The strict check forbids this on all certificates by its length bound.
The distinction concerns malformed inputs only. Every intended packet
has the same answer under both conventions.
-/

namespace PNP.Pure.Tape.Universal.Strict

theorem example_tableau : Tableau exampleData 3 2 0 := by
  refine ⟨⟨example_head, ?_, ?_⟩, ?_, ?_⟩
  · intro q hq yes
    exact (no_example_flag (Nat.zero_lt_succ 1) hq yes).elim
  · intro a ha
    exact ⟨fun i _ hi => (Nat.not_lt_zero i hi).elim, fun blank =>
      (no_example_flag (Nat.lt_succ_self 1) ha blank).elim⟩
  · intro t ht _
    constructor
    · intro _ _ _ q hq h
      exact (no_example_state ht hq h).elim
    · intro _ _ _ i hi _ a ha h
      exact (no_example_cell ht hi ha h).elim
  · intro q hq h
    exact (no_example_state (Nat.le_refl _) hq h).elim

theorem original_accepts : Universal.language 3 main :=
  ⟨exampleCert, (Universal.check_iff example_shape).mpr example_tableau⟩

theorem length_min {L : Nat} {u : Word L} (h : language L u) : headSize 2 + 3 ≤ L := by
  obtain ⟨_, l, _, r, _, n, _, shape, _⟩ := h
  have eq : l = L := split_unique certSize_poly shape.1.1
  have low := shape.1.2.1
  have header : headSize 2 ≤ headSize r :=
    Nat.add_le_add (Nat.succ_le_succ low) (lengths_increase certSize_poly low)
  have room : 3 ≤ 3*(n+1) :=
    Nat.le_trans (Nat.le_of_eq (Nat.mul_one 3).symm)
      (Nat.mul_le_mul_left 3 (Nat.succ_le_succ (Nat.zero_le n)))
  exact Nat.le_trans (Nat.add_le_add header room) (Nat.le_trans shape.2 (Nat.le_of_eq eq))

theorem strict_rejects : ¬language 3 main :=
  fun h => Nat.not_le_of_lt (show 3 < headSize 2 + 3 by decide) (length_min h)

theorem difference : ∃ x : Word 3, Universal.language 3 x ∧ ¬language 3 x :=
  ⟨main, original_accepts, strict_rejects⟩

theorem proper_subset :
    (∀ n (x : Word n), language n x → Universal.language n x) ∧
      ¬(∀ n (x : Word n), Universal.language n x → language n x) :=
  ⟨fun _ _ h => language_implies h,
    fun back => strict_rejects (back _ _ original_accepts)⟩

end PNP.Pure.Tape.Universal.Strict

#print axioms PNP.Pure.Tape.Universal.Strict.example_tableau
#print axioms PNP.Pure.Tape.Universal.Strict.original_accepts
#print axioms PNP.Pure.Tape.Universal.Strict.length_min
#print axioms PNP.Pure.Tape.Universal.Strict.strict_rejects
#print axioms PNP.Pure.Tape.Universal.Strict.difference
#print axioms PNP.Pure.Tape.Universal.Strict.proper_subset
