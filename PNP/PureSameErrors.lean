import PNP.PureSameCount

/-!
# Errors of any Boolean readout of the observations

The readout can be chosen separately at each length. It must agree
on pairs indistinguishable by the specified prefix and all indicated
clock observations. No time or computability hypothesis is imposed
on the readout itself.
-/

namespace PNP.Pure.Tape.DiagonalTime.Clash

open Balance (Unique unique_words)
open Slice Window

variable {F : Family} {d k H n m i : Nat}

def Reads (d k : Nat) (g : Word n → Bool) :=
  ∀ x y : Word n, Prefix k x y →
    (∀ i, i ≤ d → Against (budget i) x y) → g x = g y

def Mistakes (F : Family) (g : Word n → Bool) (amount : Nat) :=
  ∃ xs : List (Word n), xs.length = amount ∧ Unique xs ∧
    ∀ x ∈ xs, ¬(F n x ↔ g x = true)

theorem trial_reads {Q Γ : Type} (M : Machine Q Γ) (small : Window.Within M (budget i))
    (le : i ≤ d) (a : Q → Bool) (n k : Nat) :
    Reads d k (fun x : Word n => a (M.after x ((budget i).time n)).state) :=
  fun _ _ _ all => congrArg a (all i le M small)

theorem force_error {g : Word n → Bool} (read : Reads d k g) {x y : Word n}
    (c : Opposed F d k x y) : ¬(F n x ↔ g x = true) ∨ ¬(F n y ↔ g y = true) := by
  cases bit : g x with
  | false => exact .inl fun ok => Bool.false_ne_true (ok.mp c.1)
  | true =>
    have eq := read x y c.2.2.1 c.2.2.2
    exact .inr fun ok => c.2.1 (ok.mpr (eq.symm.trans bit))

theorem Suffixes.missed (h : Suffixes F d k H) {g : Word (H+m) → Bool}
    (read : Reads d k g) (w : Word m) :
    ∃ u : Word H, ¬(F (H+m) (append u w) ↔ g (append u w) = true) := by
  obtain ⟨u, v, pair, _⟩ := h m w
  exact (force_error read pair).elim (fun e => ⟨u, e⟩) (fun e => ⟨v, e⟩)

theorem choose_words {P : Word (H+m) → Prop}
    (all : ∀ w : Word m, ∃ u : Word H, P (append u w))
    (ws : List (Word m)) (uniq : Unique ws) :
    ∃ xs : List (Word (H+m)), xs.length = ws.length ∧ Unique xs ∧
      ∀ x ∈ xs, P x ∧ ∃ w ∈ ws, ∃ u : Word H, x = append u w := by
  induction ws with
  | nil => exact ⟨[], rfl, True.intro, fun _ h => nomatch h⟩
  | cons w ws ih =>
    obtain ⟨xs, len, distinct, source⟩ := ih uniq.2
    obtain ⟨u, yes⟩ := all w
    refine ⟨append u w :: xs, congrArg Nat.succ len, ⟨?_, distinct⟩, ?_⟩
    · intro y mem eq
      obtain ⟨v, hv, a, rfl⟩ := (source y mem).2
      exact uniq.1 v hv (suffix_same eq)
    · intro y mem
      cases mem with
      | head => exact ⟨yes, w, .head _, u, rfl⟩
      | tail _ old =>
        obtain ⟨hit, v, hv, rest⟩ := source y old
        exact ⟨hit, v, .tail _ hv, rest⟩

theorem Suffixes.errors (h : Suffixes F d k H) {g : Word (H+m) → Bool}
    (read : Reads d k g) : Mistakes F g (2^m) := by
  obtain ⟨xs, len, distinct, ok⟩ := choose_words
    (P := fun x => ¬(F (H+m) x ↔ g x = true)) (h.missed read) (words m) (unique_words m)
  exact ⟨xs, len.trans (word_count m), distinct, fun x mem => (ok x mem).1⟩

theorem fraction (H m : Nat) : 2^H * 2^m = (words (H+m)).length := by
  rw [word_count]
  induction m with
  | zero => exact Nat.mul_one _
  | succ m ih =>
    exact (reassociate _ _ 2).symm.trans (congrArg (fun a => a*2) ih)

end PNP.Pure.Tape.DiagonalTime.Clash

#print axioms PNP.Pure.Tape.DiagonalTime.Clash.trial_reads
#print axioms PNP.Pure.Tape.DiagonalTime.Clash.force_error
#print axioms PNP.Pure.Tape.DiagonalTime.Clash.Suffixes.missed
#print axioms PNP.Pure.Tape.DiagonalTime.Clash.choose_words
#print axioms PNP.Pure.Tape.DiagonalTime.Clash.Suffixes.errors
#print axioms PNP.Pure.Tape.DiagonalTime.Clash.fraction
