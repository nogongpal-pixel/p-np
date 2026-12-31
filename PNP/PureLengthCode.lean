import PNP.PureLengthClock

/-!
# One polynomial-time verifier for all exact-width NP languages

The input x is unchanged. The polynomial specifying the exact number
of witness bits is allowed to depend on the source language. A lower
bound against the variable-width projections does not by itself
choose a single width that defeats all polynomial-time deciders.
-/

namespace PNP.Pure.Tape.LengthCode

variable {F : Family}

theorem represents (np : InNP F) : ∃ q, Poly q ∧
    ∀ n (x : Word n), F n x ↔ ∃ y : Word (q n), verify (n+q n) (append x y) := by
  obtain ⟨V, q, ⟨Q, Γ, M, T, clock, dec⟩, len, spec⟩ := np
  exact ⟨adjusted M T q, adjusted_poly M clock len,
    fun n x => (spec n x).trans (projection M dec q x)⟩

theorem exact_iff : InNP F ↔ ∃ q, Poly q ∧
    ∀ n (x : Word n), F n x ↔ ∃ y : Word (q n), verify (n+q n) (append x y) :=
  ⟨represents, fun ok => ok.elim fun q h => ⟨verify, q, verify_p, h⟩⟩

theorem all_np : ∃ V, InP V ∧
    ∀ F, InNP F ↔ ∃ q, Poly q ∧
      ∀ n (x : Word n), F n x ↔ ∃ y : Word (q n), V (n+q n) (append x y) :=
  ⟨verify, verify_p, fun _ => exact_iff⟩

def family (q : Nat → Nat) : Family :=
  fun n x => ∃ y : Word (q n), verify (n+q n) (append x y)

theorem family_np {q : Nat → Nat} (len : Poly q) : InNP (family q) :=
  exact_iff.mpr ⟨q, len, fun _ _ => Iff.rfl⟩

theorem equality_iff : PeqNP ↔ ∀ q, Poly q → InP (family q) := by
  constructor
  · exact fun h _ len => (h _).mpr (family_np len)
  · intro all G
    refine ⟨p_subset_np, ?_⟩
    intro np
    obtain ⟨q, len, ok⟩ := represents np
    exact Branch.transfer (all q len) ok

theorem outside_iff : Window.Witness ↔ ∃ q, Poly q ∧ ¬InP (family q) := by
  constructor
  · rintro ⟨G, np, outside⟩
    obtain ⟨q, len, ok⟩ := represents np
    exact ⟨q, len, fun p => outside (Branch.transfer p ok)⟩
  · rintro ⟨q, len, hard⟩
    exact ⟨family q, family_np len, hard⟩

end PNP.Pure.Tape.LengthCode

#print axioms PNP.Pure.Tape.LengthCode.represents
#print axioms PNP.Pure.Tape.LengthCode.exact_iff
#print axioms PNP.Pure.Tape.LengthCode.all_np
#print axioms PNP.Pure.Tape.LengthCode.family_np
#print axioms PNP.Pure.Tape.LengthCode.equality_iff
#print axioms PNP.Pure.Tape.LengthCode.outside_iff
