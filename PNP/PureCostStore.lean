import PNP.PureCostRows

/-!
# Storing and recovering a bounded circuit record

The row address starts immediately after the design. On that part
of the word, a radix decomposition gives the row and column indices.
All used entries are strictly inside amount D.
-/

namespace PNP.Pure.Tape.Peak.Cert

open TraceBound Universal Lift

variable {D n s t i j M base : Nat} {T : Bits} {rows : Nat → Bits} {z : Word M}

theorem row_le (hn : n ≤ D) (hs : s ≤ D) : Gate.rowSpan n s ≤ Gate.rowSpan D D :=
  Nat.succ_le_succ (Nat.add_le_add
    (Nat.add_le_add_right (Nat.mul_le_mul_left 6 (Nat.succ_le_succ hn)) 2) hs)

theorem table_le (hn : n ≤ D) (hs : s ≤ D) : Gate.tableSize n s ≤ Gate.tableSize D D :=
  Nat.mul_le_mul (Nat.succ_le_succ hs) (Nat.mul_le_mul_right 2 (row_le hn hs))

theorem row_room (hn : n ≤ D) (ht : t ≤ D) (hs : s ≤ D) (hi : i < t)
    (hj : j < Gate.rowSpan n s) :
    Gate.tableSize n s + (i * Gate.rowSpan n s + j) < amount D := by
  have lt : i * Gate.rowSpan n s + j < t * Gate.rowSpan n s :=
    put_below hi (Nat.le_of_lt_succ hj)
  have small := Nat.lt_of_lt_of_le lt (Nat.mul_le_mul ht (row_le hn hs))
  exact Nat.add_lt_add_of_le_of_lt (table_le hn hs) small

theorem remove_base (k a : Nat) : k + a - k = a := by
  induction k with
  | zero => exact Nat.zero_add a
  | succ k ih =>
    rw [Nat.succ_add, Nat.succ_sub_succ_eq_sub]
    exact ih

def grid (n s : Nat) (T : Bits) (rows : Nat → Bits) : Bits := fun a =>
  if a < Gate.tableSize n s then T a
  else
    let u := readDigit (Gate.outOff n s) (a - Gate.tableSize n s)
    rows u.1 u.2

def block (D n s : Nat) (T : Bits) (rows : Nat → Bits) : Word (amount D) :=
  takeWord (grid n s T rows) (amount D)

theorem grid_read (T : Bits) (rows : Nat → Bits) (i : Nat) (hj : j < Gate.rowSpan n s) :
    grid n s T rows (Gate.tableSize n s + (i * Gate.rowSpan n s + j)) = rows i j := by
  unfold grid
  rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right _ _)), remove_base]
  change (let u := readDigit (Gate.outOff n s) (Universal.put (Gate.outOff n s) i j)
          rows u.1 u.2) = rows i j
  rw [read_put i (Nat.le_of_lt_succ hj)]

theorem table_written (hn : n ≤ D) (hs : s ≤ D)
    (h : Gate.Writes z base (amount D) (stream (block D n s T rows))) :
    Gate.Writes z base (Gate.tableSize n s) T := by
  intro j hj
  have room : j < amount D :=
    Nat.lt_of_lt_of_le hj (Nat.le_trans (table_le hn hs) (Nat.le_add_right _ _))
  exact (h _ room).trans ((in_word _ room).trans (ite_eq_left hj))

theorem row_written (hn : n ≤ D) (ht : t ≤ D) (hs : s ≤ D)
    (h : Gate.Writes z base (amount D) (stream (block D n s T rows))) (hi : i < t) :
    Gate.Writes z (rowAt base n s i) (Gate.rowSpan n s) (rows i) := by
  intro j hj
  have room := row_room hn ht hs hi hj
  unfold rowAt
  rw [Nat.add_assoc base, Nat.add_assoc (Gate.tableSize n s)]
  exact (h _ room).trans ((in_word _ room).trans (grid_read T rows i hj))

end PNP.Pure.Tape.Peak.Cert

#print axioms PNP.Pure.Tape.Peak.Cert.row_le
#print axioms PNP.Pure.Tape.Peak.Cert.table_le
#print axioms PNP.Pure.Tape.Peak.Cert.row_room
#print axioms PNP.Pure.Tape.Peak.Cert.remove_base
#print axioms PNP.Pure.Tape.Peak.Cert.grid_read
#print axioms PNP.Pure.Tape.Peak.Cert.table_written
#print axioms PNP.Pure.Tape.Peak.Cert.row_written
