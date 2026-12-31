import PNP.PureCostPins

/-!
# Soundness of a circuit certificate

One design is shared by all rows. The binary sheet matches the row
for each input to the corresponding truth-table position.
-/

namespace PNP.Pure.Tape.Peak.Cert

open TraceBound Universal Lift

variable {M L S base row f n t s i : Nat} {z : Word M} {v : Bits}

theorem lanes_iff (hn : n ≤ L) (hi : i ≤ L+L) (good : Binary.Good z S L)
    (x : Word n) (whereAt : value x = i) :
    Lanes z L S row n i ↔ Same (Gate.pins z n row) (fan x) := by
  subst i
  have bits : ∀ j, j < n → stream z (Binary.slot S L (value x)+j) = stream x j :=
    fun j lt => (Binary.good_bits good hi (Nat.le_trans (Nat.le_of_lt lt) hn)).trans
      (dig_value x j)
  have top : stream x n = false := dite_eq_right (Nat.lt_irrefl n)
  constructor
  · intro h p
    have lane := h p.1.val p.1.isLt
    have bound : p.2.val ≤ n := Nat.le_of_lt_succ p.2.isLt
    change stream z (row + (p.1.val*(n+1)+p.2.val)) = stream x p.2.val
    cases Nat.lt_or_eq_of_le bound with
    | inl lt => exact (lane.1 _ lt).trans (bits _ lt)
    | inr e =>
      rw [e]
      exact lane.2.trans top.symm
  · intro h a ha
    constructor
    · intro j lt
      exact (h (⟨a, ha⟩, ⟨j, Nat.lt_succ_of_lt lt⟩)).trans (bits j lt).symm
    · exact (h (⟨a, ha⟩, ⟨n, Nat.lt_succ_self n⟩)).trans top

theorem get (hn : n ≤ L) (ht : t ≤ L) (big : t = 2^n) (good : Binary.Good z S L)
    (written : Gate.Writes z f t v) (cert : Valid z L S base f n t s) : Fits n v s := by
  obtain ⟨p, bound, shows⟩ := cert.1.program
  apply fits_pins.mpr
  refine ⟨p, bound, ?_⟩
  intro x
  have lt := Nat.lt_of_lt_of_eq (value_lt x) big.symm
  have le := Nat.le_trans (Nat.le_of_lt lt) (Nat.le_trans ht (Nat.le_add_right _ L))
  obtain ⟨valid, lanes, out⟩ := cert.2 _ lt
  have pins := (lanes_iff hn le good x rfl).mp lanes
  have read := shows.sound (Gate.field_writes _ _ _) valid (fan x) pins
  exact read.symm.trans (out.trans (written _ lt))

end PNP.Pure.Tape.Peak.Cert

#print axioms PNP.Pure.Tape.Peak.Cert.lanes_iff
#print axioms PNP.Pure.Tape.Peak.Cert.get
