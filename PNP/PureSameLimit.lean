import PNP.PureSameLimitTogether

/-!
# A deterministic comparison at each fixed budget

The prefix, suffix, multiplicity and observation lower bounds can
all hold for a language in P if it may depend on the budget d.
The two languages agree on the selected samples. This does not assert
agreement on arbitrary inputs or provide a decision procedure for
the full projected language.
-/

namespace PNP.Pure.Tape.DiagonalTime

open Clash Control

theorem same_limit (d : Nat) : ∃ G, InP G ∧
    ∃ H, Poly H ∧ ∀ k, Suffixes G d k (H k) ∧
      ∀ m, Many G d k (H k+m) (2^m) ∧
        ∀ g : Word (H k+m) → Bool, Reads d k g → Mistakes G g (2^m) := by
  obtain ⟨A, _, all⟩ := observations d
  have p := control_p A
  refine ⟨control A, p, headThreshold A, threshold_poly A, ?_⟩
  intro k
  have h := control_suffixes A all k
  exact ⟨h, fun m => ⟨h.count (p_subset_np p) m, fun _ read => h.errors read⟩⟩

theorem same_companion : ∃ V, InP V ∧
    ∀ d : Nat, ∃ q, Poly q ∧ ∃ F, InNP F ∧
      (∀ n (x : Word n), F n x ↔ ∃ y : Word (q n), V (n+q n) (append x y)) ∧
      ∃ G, InP G ∧ ∃ H, Poly H ∧ ∀ k, Linked F G d k (H k) ∧
        ∀ m (g : Word (H k+m) → Bool), Reads d k g → CommonErrors F G g (2^m) := by
  refine ⟨check, check_in_p, ?_⟩
  intro d
  obtain ⟨A, halt, all⟩ := observations d
  have width := cost_poly A.bound
  refine ⟨cost A.time, width, project (cost A.time), in_np width, fun _ _ => Iff.rfl,
    control A, control_p A, headThreshold A, threshold_poly A, ?_⟩
  intro k
  have link := together A halt all k
  exact ⟨link, fun _ _ read => link.errors read⟩

end PNP.Pure.Tape.DiagonalTime

#print axioms PNP.Pure.Tape.DiagonalTime.same_limit
#print axioms PNP.Pure.Tape.DiagonalTime.same_companion
