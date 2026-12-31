import PNP.PureSameErrors

/-!
# Many simultaneous same-length collisions above a polynomial threshold

One verifier works throughout. The certificate width and the projected
language may depend on the observation budget d. They are fixed before
the common prefix requirement k is supplied. The length threshold is
polynomial in k. Prefix k covers positions 0 through k inclusive.

This does not supply one language defeating all budgets.
-/

namespace PNP.Pure.Tape.DiagonalTime

open Clash Slice Window

def headThreshold (A : Uniform.Trial) (k : Nat) := Universal.headSize (radius A k)

theorem threshold_poly (A : Uniform.Trial) : Poly (headThreshold A) :=
  have r : Poly (radius A) :=
    (Poly.variableN.add (.constant 2)).add
      (.constant (A.machine.states.length + A.machine.symbols.length))
  (r.add (.constant 1)).add (Universal.certSize_poly.compose r)

theorem same_budget : ∃ V, InP V ∧
    ∀ d : Nat, ∃ q, Poly q ∧ ∃ F, InNP F ∧
      (∀ n (x : Word n), F n x ↔ ∃ y : Word (q n), V (n+q n) (append x y)) ∧
      ∃ H, Poly H ∧ ∀ k, Suffixes F d k (H k) := by
  refine ⟨check, check_in_p, ?_⟩
  intro d
  obtain ⟨A, halt, refineAll⟩ := observations d
  have width := cost_poly A.bound
  exact ⟨cost A.time, width, project (cost A.time), in_np width, fun _ _ => Iff.rfl,
    headThreshold A, threshold_poly A, headers A halt refineAll⟩

theorem same_dense : ∃ V, InP V ∧
    ∀ d : Nat, ∃ q, Poly q ∧ ∃ F, InNP F ∧
      (∀ n (x : Word n), F n x ↔ ∃ y : Word (q n), V (n+q n) (append x y)) ∧
      ∃ H, Poly H ∧ ∀ k m, Many F d k (H k+m) (2^m) ∧
        ∀ g : Word (H k+m) → Bool, Reads d k g → Mistakes F g (2^m) := by
  obtain ⟨V, p, all⟩ := same_budget
  refine ⟨V, p, ?_⟩
  intro d
  obtain ⟨q, width, F, np, spec, H, hp, many⟩ := all d
  exact ⟨q, width, F, np, spec, H, hp, fun k m =>
    ⟨(many k).count np m, fun _ read => (many k).errors read⟩⟩

theorem same_suffixes : ∃ V, InP V ∧
    ∀ d k : Nat, ∃ q, Poly q ∧ ∃ F, InNP F ∧
      (∀ n (x : Word n), F n x ↔ ∃ y : Word (q n), V (n+q n) (append x y)) ∧
      ∃ H, ∀ m (w : Word m), ∃ u v : Word H,
        F (H+m) (append u w) ∧ ¬F (H+m) (append v w) ∧
        Prefix k (append u w) (append v w) ∧
        ∀ i, i ≤ d → Against (budget i) (append u w) (append v w) := by
  obtain ⟨V, p, all⟩ := same_budget
  refine ⟨V, p, ?_⟩
  intro d k
  obtain ⟨q, width, F, np, spec, H, _, many⟩ := all d
  refine ⟨q, width, F, np, spec, H k, ?_⟩
  intro m w
  obtain ⟨u, v, pair⟩ := many k m w
  exact ⟨u, v, pair.1⟩

theorem same_length : ∃ V, InP V ∧
    ∀ d k : Nat, ∃ q, Poly q ∧ ∃ F, InNP F ∧
      (∀ n (x : Word n), F n x ↔ ∃ y : Word (q n), V (n+q n) (append x y)) ∧
      ∃ H, ∀ n, H ≤ n → ∃ x y : Word n,
        F n x ∧ ¬F n y ∧ Prefix k x y ∧ ∀ i, i ≤ d → Against (budget i) x y := by
  obtain ⟨V, p, all⟩ := same_budget
  refine ⟨V, p, ?_⟩
  intro d k
  obtain ⟨q, width, F, np, spec, H, _, many⟩ := all d
  exact ⟨q, width, F, np, spec, H k, fun _ large => (many k).every_length large⟩

end PNP.Pure.Tape.DiagonalTime

#print axioms PNP.Pure.Tape.DiagonalTime.threshold_poly
#print axioms PNP.Pure.Tape.DiagonalTime.same_budget
#print axioms PNP.Pure.Tape.DiagonalTime.same_dense
#print axioms PNP.Pure.Tape.DiagonalTime.same_suffixes
#print axioms PNP.Pure.Tape.DiagonalTime.same_length
