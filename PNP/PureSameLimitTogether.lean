import PNP.PureSameLimitCode

/-!
# Shared collisions and shared errors

The deterministic comparison language and the projected language
can use the very same pairs. Each allowed readout is wrong for both
languages on a single set of distinct inputs of the indicated size.
-/

namespace PNP.Pure.Tape.DiagonalTime.Control

open Clash Slice

variable {F G : Family} {n m H k d : Nat}

def Linked (F G : Family) (d k H : Nat) :=
  ∀ m (w : Word m), ∃ u v : Word H,
    Opposed F d k (append u w) (append v w) ∧
    Opposed G d k (append u w) (append v w) ∧ Sub (append v w) (append u w)

theorem together (A : Uniform.Trial) (halt : Settled A) (all : CoversBudget A d)
    (k : Nat) : Linked (project (cost A.time)) (control A) d k (headThreshold A k) := by
  intro m w
  let R := radius A k
  obtain ⟨a, b, less, same, off, on⟩ := opposite_labels A.machine.stateEq (observe A R w)
    A.machine.states A.machine.allStates
  have room := enough A k
  have yes := (control_iff A room w a).mpr (Bool.eq_false_iff.mp off)
  have no : ¬control A _ (sample A R w b) := fun hit => (control_iff A room w b).mp hit on
  have pre := code_prefix (relabeled A.machine a) (relabeled A.machine b) (above A k) w
  have tests := all _ (sample A R w a) (sample A R w b) same
  exact ⟨Code (relabeled A.machine a) R, Code (relabeled A.machine b) R,
    ⟨(on_samples A halt room w a).mp yes, fun hit => no ((on_samples A halt room w b).mpr hit),
      pre, tests⟩,
    ⟨yes, no, pre, tests⟩, append_sub (code_sub _ less _) (fun _ h => h)⟩

def CommonErrors (F G : Family) (g : Word n → Bool) (amount : Nat) :=
  ∃ xs : List (Word n), xs.length = amount ∧ Balance.Unique xs ∧
    ∀ x ∈ xs, ¬(F n x ↔ g x = true) ∧ ¬(G n x ↔ g x = true)

theorem Linked.common (link : Linked F G d k H) {g : Word (H+m) → Bool}
    (read : Reads d k g) (w : Word m) :
    ∃ u : Word H, ¬(F (H+m) (append u w) ↔ g (append u w) = true) ∧
      ¬(G (H+m) (append u w) ↔ g (append u w) = true) := by
  obtain ⟨u, v, f, h, _⟩ := link m w
  cases bit : g (append u w) with
  | false =>
    exact ⟨u, fun ok => Bool.false_ne_true (bit.symm.trans (ok.mp f.1)),
      fun ok => Bool.false_ne_true (bit.symm.trans (ok.mp h.1))⟩
  | true =>
    have yes := (read _ _ f.2.2.1 f.2.2.2).symm.trans bit
    exact ⟨v, fun ok => f.2.1 (ok.mpr yes), fun ok => h.2.1 (ok.mpr yes)⟩

theorem Linked.errors (link : Linked F G d k H) {g : Word (H+m) → Bool}
    (read : Reads d k g) : CommonErrors F G g (2^m) := by
  obtain ⟨xs, len, distinct, ok⟩ := choose_words
    (P := fun x => ¬(F (H+m) x ↔ g x = true) ∧ ¬(G (H+m) x ↔ g x = true))
    (link.common read) (words m) (Balance.unique_words m)
  exact ⟨xs, len.trans (word_count m), distinct, fun x mem => (ok x mem).1⟩

end PNP.Pure.Tape.DiagonalTime.Control

#print axioms PNP.Pure.Tape.DiagonalTime.Control.together
#print axioms PNP.Pure.Tape.DiagonalTime.Control.Linked.common
#print axioms PNP.Pure.Tape.DiagonalTime.Control.Linked.errors
