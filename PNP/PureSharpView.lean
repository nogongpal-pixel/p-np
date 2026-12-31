import PNP.PureSharpSized
import PNP.PureSharpJoined

/-!
# Address fields for the common positive record

The four fields include all variable arguments of a legal request.
The last two arguments are always zero.
-/

namespace PNP.Pure.Tape.TraceBound.Sharp.Scan

open Universal Universal.TableauProof

structure View (r : Nat) where
  tag : Nat
  time : Nat
  col : Nat
  sym : Nat
  label : tag ≤ top (r+1)
  when_ : time ≤ top (r+1)
  where_ : col ≤ top (r+1)
  letter : sym ≤ top (r+1)

variable {r m : Nat}

def pins (z : View r) := address r z.tag z.time z.col z.sym 0 0

theorem read_field {f : View r → Nat} (d : Fin 6)
    (seen : ∀ z : View r, ∀ j : Fin (r+1), pins z (d,j) = dig (f z) j.val)
    (bound : ∀ z : View r, f z ≤ top (r+1)) : Digits pins f (r+1) := by
  refine ⟨fun z => top_iff.mp (bound z),?_⟩
  intro k
  if low : k < r+1 then
    exact (Run.pin pins (d,⟨k,low⟩)).agree fun z => seen _ _
  else
    exact (Run.lit pins false).agree fun z =>
      (beyond (top_iff.mp (bound z)) (Nat.le_of_not_lt low)).symm

theorem tag_digits (r : Nat) : Digits (pins (r := r)) View.tag (r+1) :=
  read_field tagAxis (fun _ _ => rfl) View.label

theorem time_digits (r : Nat) : Digits (pins (r := r)) View.time (r+1) :=
  read_field timeAxis (fun _ _ => rfl) View.when_

theorem col_digits (r : Nat) : Digits (pins (r := r)) View.col (r+1) :=
  read_field indexAxis (fun _ _ => rfl) View.where_

theorem symbol_digits (r : Nat) : Digits (pins (r := r)) View.sym (r+1) :=
  read_field ⟨3,by decide⟩ (fun _ _ => rfl) View.letter

theorem last_time (r : Nat) :
    Sized r (pins (r := r)) (fun z => dig z.time 0) 0 :=
  Sized.unpriced ((time_digits r).2 0)

theorem write_state (labels : 5 ≤ top (r+1)) (q : Q) :
    Sized r (pins (r := r)) (fun z => z.col == Index.stateIndex machine q) 15 :=
  (col_digits r).eq (Digits.fixed _ (Nat.le_trans (state_le machine legal.2.1 q) labels))

theorem write_symbol (labels : 5 ≤ top (r+1)) (a : Origin.Pair) :
    Sized r (pins (r := r)) (fun z => z.sym == Index.symbolIndex machine a) 15 :=
  (symbol_digits r).eq (Digits.fixed _ (Nat.le_trans (symbol_le machine legal.2.2 a) labels))

theorem position_cost (len : m ≤ top (r+1)) :
    Sized r (pins (r := r)) (fun z => z.col == position m z.time) 46 := by
  have short := Digits.fixed (pins (r := r)) len
  have time := (time_digits r).half
  have i := col_digits r
  apply (short.condition time (i.eq short) (i.eq time)).agree
  intro z
  unfold position
  if lt : m < half z.time then rw [ite_eq_left lt,ite_eq_left lt]
  else rw [ite_eq_right lt,ite_eq_right lt]

theorem status_cost (labels : 5 ≤ top (r+1)) (len : m*2 ≤ top (r+1)) :
    Sized r (pins (r := r)) (fun z => z.col == Index.stateIndex machine (status m z.time)) 114 := by
  have w := write_state labels
  have time := time_digits r
  have inside := (last_time r).select (P := fun z => dig z.time 0 = true)
    (w probe) (w seek) (fun _ => Iff.rfl)
  have step := (Digits.fixed _ len).condition time (w success) inside
  apply (time.branch (Digits.fixed _ (Nat.zero_le _)) (w first) step).agree
  intro z
  unfold status
  if zero : z.time = 0 then
    rw [ite_eq_left zero,ite_eq_left zero]
  else
    rw [ite_eq_right zero,ite_eq_right zero]
    if late : m*2 < z.time then
      rw [ite_eq_left late,ite_eq_left late]
    else
      rw [ite_eq_right late,ite_eq_right late]
      if odd : dig z.time 0 = true then rw [ite_eq_left odd,ite_eq_left odd]
      else rw [ite_eq_right odd,ite_eq_right odd]

theorem sample_cost (labels : 5 ≤ top (r+1)) (len : m ≤ top (r+1)) (v : Origin.Pair) :
    Sized r (pins (r := r)) (fun z => z.sym == Index.symbolIndex machine (sample m z.time z.col v)) 128 := by
  have w := write_symbol labels
  have time := (time_digits r).half
  have i := col_digits r
  have markerTest := (i.eq time).and (last_time r)
  have active := markerTest.select
    (P := fun z => z.col = half z.time ∧ dig z.time 0 = true) (w marker) (w v)
    (fun _ => (and_bit _ _).symm.trans
      ⟨fun h => ⟨TableauProof.number.mp h.1,h.2⟩,fun h => ⟨TableauProof.number.mpr h.1,h.2⟩⟩)
  have stem := i.condition time (w empty) active
  apply (i.condition (Digits.fixed _ len) stem (w empty)).agree
  intro z
  unfold sample
  if low : z.col < m then
    rw [ite_eq_left low,ite_eq_left low]
    if old : z.col < half z.time then
      rw [ite_eq_left old,ite_eq_left old]
    else
      rw [ite_eq_right old,ite_eq_right old]
      if marked : z.col = half z.time ∧ dig z.time 0 = true then
        rw [ite_eq_left marked,ite_eq_left marked]
      else rw [ite_eq_right marked,ite_eq_right marked]
  else rw [ite_eq_right low,ite_eq_right low]

end PNP.Pure.Tape.TraceBound.Sharp.Scan

#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.read_field
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.tag_digits
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.time_digits
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.col_digits
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.symbol_digits
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.last_time
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.write_state
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.write_symbol
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.position_cost
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.status_cost
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.sample_cost
