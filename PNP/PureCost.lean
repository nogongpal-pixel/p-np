import PNP.PureCostForm
import PNP.PureCostStore

/-!
# Certificate completeness for the gate count of a truth table

For a fixed circuit and truth table, a single finite witness block
works for every ambient word carrying the specified fields. The
actual addresses of the fields are arbitrary. Soundness is given
by get, and the bounded test itself by valid_form.
-/

namespace PNP.Pure.Tape.Peak.Cert

open TraceBound Universal Lift

variable {D n s t : Nat} {v : Bits}

theorem send (hn : n ≤ D) (ht : t ≤ D) (hs : s ≤ D) (big : t = 2^n)
    (fits : Fits n v s) :
    ∃ u : Word (amount D), ∀ (M : Nat) (z : Word M) (L S base f : Nat),
      n ≤ L → t ≤ L → Binary.Good z S L → Gate.Writes z f t v →
      Gate.Writes z base (amount D) (stream u) → Valid z L S base f n t s := by
  obtain ⟨T, rows, design, ok⟩ := rows_exist big fits
  refine ⟨block D n s T rows, ?_⟩
  intro M z L S base f low enough good written copied
  have table := table_written hn hs copied
  refine ⟨table.valid.mpr design, ?_⟩
  intro i hi
  have placed := row_written hn ht hs copied hi
  obtain ⟨x, eq, pins, eval, answer⟩ := ok i hi
  have le := Nat.le_trans (Nat.le_of_lt hi) (Nat.le_trans enough (Nat.le_add_right _ L))
  have inputs := (lanes_iff (row := rowAt base n s i) low le good x eq).mpr
    (fun p => (placed.pins p).trans (pins p))
  exact ⟨(table.eval placed).mpr eval, inputs, placed.output.trans
    (answer.trans (written i hi).symm)⟩

end PNP.Pure.Tape.Peak.Cert

#print axioms PNP.Pure.Tape.Peak.Cert.send
