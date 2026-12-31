import PNP.PureRadix

/-!
# A word of six finite tables

The coordinates have radix R+1. A cyclic counter gives a left inverse
for one address digit, including at R = 0. Reading back the five digits
gives an exact bit at each legal address.
-/

namespace PNP.Pure.Tape.Universal

variable {R i j k m t q a u b w : Nat}

theorem put_below (low : i < k) (digit : j ≤ R) : put R i j < put R k 0 := by
  have block : i * (R+1) + (R+1) ≤ k * (R+1) :=
    Nat.le_trans (Nat.le_of_eq (Nat.succ_mul i (R+1)).symm)
      (Nat.mul_le_mul_right (R+1) low)
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.succ_le_succ digit) _) block

theorem place_lt (ht : t < 6) (hq : q ≤ R) (ha : a ≤ R) (hu : u ≤ R)
    (hb : b ≤ R) (hw : w ≤ R) : place R t q a u b w < place R 6 0 0 0 0 0 :=
  put_below (put_below (put_below (put_below (put_below ht hq) ha) hu) hb) hw

def tickDigit (R : Nat) (v : Nat × Nat) : Nat × Nat :=
  if v.2 < R then (v.1,v.2+1) else (v.1+1,0)

def readDigit (R : Nat) : Nat → Nat × Nat
  | 0 => (0,0)
  | m+1 => tickDigit R (readDigit R m)

theorem read_offset (h : readDigit R m = (i,0)) (le : j ≤ R) :
    readDigit R (m+j) = (i,j) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    change tickDigit R (readDigit R (m+j)) = (i,j+1)
    rw [ih (Nat.le_of_succ_le le)]
    exact ite_eq_left le

theorem read_base (R i : Nat) : readDigit R (i * (R+1)) = (i,0) := by
  induction i with
  | zero =>
    rw [Nat.zero_mul]
    rfl
  | succ i ih =>
    rw [Nat.succ_mul]
    change tickDigit R (readDigit R (i * (R+1) + R)) = (i+1,0)
    rw [read_offset ih (Nat.le_refl R)]
    exact ite_eq_right (Nat.lt_irrefl R)

theorem read_put (i : Nat) (digit : j ≤ R) : readDigit R (put R i j) = (i,j) :=
  read_offset (read_base R i) digit

abbrev TableBit := Nat → Nat → Nat → Nat → Nat → Nat → Bool

def readTable (R : Nat) (p : TableBit) (i : Nat) : Bool :=
  let dw := readDigit R i
  let db := readDigit R dw.1
  let du := readDigit R db.1
  let da := readDigit R du.1
  let dq := readDigit R da.1
  p dq.1 dq.2 da.2 du.2 db.2 dw.2

theorem table_at (R : Nat) (p : TableBit) (t : Nat) (hq : q ≤ R) (ha : a ≤ R)
    (hu : u ≤ R) (hb : b ≤ R) (hw : w ≤ R) :
    readTable R p (place R t q a u b w) = p t q a u b w := by
  unfold readTable place
  rw [read_put _ hw]
  dsimp only
  rw [read_put _ hb]
  dsimp only
  rw [read_put _ hu]
  dsimp only
  rw [read_put _ ha]
  dsimp only
  rw [read_put _ hq]

def tile (R : Nat) (p : TableBit) : Word (place R 6 0 0 0 0 0) :=
  fun z => readTable R p z.val

theorem tile_at (R : Nat) (p : TableBit) {t q a u b w : Nat}
    (ht : t < 6) (hq : q ≤ R) (ha : a ≤ R) (hu : u ≤ R) (hb : b ≤ R) (hw : w ≤ R) :
    Lift.stream (tile R p) (place R t q a u b w) = p t q a u b w :=
  (Lift.in_word _ (place_lt ht hq ha hu hb hw)).trans (table_at R p t hq ha hu hb hw)


end PNP.Pure.Tape.Universal

#print axioms PNP.Pure.Tape.Universal.put_below
#print axioms PNP.Pure.Tape.Universal.place_lt
#print axioms PNP.Pure.Tape.Universal.read_offset
#print axioms PNP.Pure.Tape.Universal.read_base
#print axioms PNP.Pure.Tape.Universal.read_put
#print axioms PNP.Pure.Tape.Universal.table_at
#print axioms PNP.Pure.Tape.Universal.tile_at
