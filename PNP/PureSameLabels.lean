import PNP.PureUniform

/-!
# Opposite labels at a common selected state

A selector observes one state for each Boolean labeling of a finite
state space. Start with every label false. At each step turn on the
label of the observed state. When a state recurs, its first visit and
the later observation have opposite labels. The state list may have
duplicates. The selector need not respect function extensionality.
-/

namespace PNP.Pure.Tape.DiagonalTime.Clash

variable {Q : Type} (eq : DecidableEq Q) (focus : (Q → Bool) → Q)

def chain : Nat → Q → Bool
  | 0 => fun _ => false
  | t+1 =>
    let prior := chain t
    fun q => @ite Bool (q = focus prior) (eq _ _) true (prior q)

theorem chain_next (t : Nat) (q : Q) :
    chain eq focus (t+1) q = true ↔
      q = focus (chain eq focus t) ∨ chain eq focus t q = true := by
  letI := eq
  change (if q = focus (chain eq focus t) then true else chain eq focus t q) = true ↔ _
  cases eq q (focus (chain eq focus t)) with
  | isTrue hit => exact ⟨fun _ => .inl hit, fun _ => ite_eq_left hit⟩
  | isFalse miss =>
    rw [ite_eq_right miss]
    exact ⟨Or.inr, fun w => w.elim (fun h => (miss h).elim) id⟩

theorem chain_mono {i j : Nat} (le : i ≤ j) :
    Sub (chain eq focus i) (chain eq focus j) := by
  induction le with
  | refl => exact fun _ h => h
  | step _ ih => exact fun q h => (chain_next eq focus _ q).mpr (.inr (ih q h))

theorem first_mark {j : Nat} {q : Q} (on : chain eq focus j q = true) :
    ∃ i, i < j ∧ focus (chain eq focus i) = q ∧ chain eq focus i q = false := by
  induction j with
  | zero => exact (Bool.false_ne_true on).elim
  | succ j ih =>
    cases bit : chain eq focus j q with
    | true =>
      obtain ⟨i, lt, prior⟩ := ih bit
      exact ⟨i, Nat.lt_succ_of_lt lt, prior⟩
    | false =>
      have step := (chain_next eq focus j q).mp on
      exact ⟨j, Nat.lt_succ_self _, step.elim Eq.symm
        (fun yes => (Bool.false_ne_true (bit.symm.trans yes)).elim), bit⟩

include eq in
theorem opposite_labels (states : List Q) (cover : ∀ q, q ∈ states) :
    ∃ a b : Q → Bool, Sub a b ∧ focus a = focus b ∧
      a (focus a) = false ∧ b (focus b) = true := by
  let f := fun t => focus (chain eq focus t)
  obtain ⟨i, j, lt, _, same⟩ := Uniform.repeat_pair eq _ states rfl f (fun _ _ => cover _)
  have on : chain eq focus j (f j) = true :=
    chain_mono eq focus lt _ ((chain_next eq focus i _).mpr (.inl same.symm))
  obtain ⟨l, early, selected, prior⟩ := first_mark eq focus on
  exact ⟨chain eq focus l, chain eq focus j, chain_mono eq focus (Nat.le_of_lt early),
    selected, (congrArg (chain eq focus l) selected).trans prior, on⟩

end PNP.Pure.Tape.DiagonalTime.Clash

#print axioms PNP.Pure.Tape.DiagonalTime.Clash.chain_next
#print axioms PNP.Pure.Tape.DiagonalTime.Clash.chain_mono
#print axioms PNP.Pure.Tape.DiagonalTime.Clash.first_mark
#print axioms PNP.Pure.Tape.DiagonalTime.Clash.opposite_labels
