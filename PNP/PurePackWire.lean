import PNP.PureEncoding
import PNP.PureUniformPins

/-!
# Wires for a fixed header followed by the encoded input

The header, padding and constant slots use two shared constant pins.
Every remaining slot reads a single source pin or its complement.
-/

namespace PNP.Pure.Tape.Universal.PackCost

open PNP.Pure.Tape.Lift

variable {n : Nat} {V : Type}

def slotPin (pos neg : Fin n → V) (lit : Bool → V) (i r : Nat) : V :=
  if h : i < n then
    match r with
    | 0 => neg ⟨i,h⟩
    | 1 => pos ⟨i,h⟩
    | _+2 => lit false
  else lit (digit hole r)

def wire (R : Nat) (d : Index.Description) (pos neg : Fin n → V) (lit : Bool → V)
    (i : Nat) : V :=
  if h : i < headSize R then lit (headerWord R d ⟨i,h⟩)
  else
    let j := minus i (headSize R)
    slotPin pos neg lit (Lift.index j) (slot j)

variable {x : Word n} {y : Input V} {pos neg : Fin n → V} {lit : Bool → V}

theorem slot_value (raw : ∀ i, y (pos i) = x i) (inv : ∀ i, y (neg i) = !x i)
    (bits : ∀ b, y (lit b) = b) (i r : Nat) :
    y (slotPin pos neg lit i r) = digit (symbol x i) r := by
  unfold slotPin symbol
  if h : i < n then
    rw [dite_eq_left h,dite_eq_left h]
    match r with
    | 0 => exact inv ⟨i,h⟩
    | 1 => exact raw ⟨i,h⟩
    | _+2 => exact bits false
  else
    rw [dite_eq_right h,dite_eq_right h]
    exact bits _

theorem wire_value (R : Nat) (d : Index.Description) (m : Nat)
    (raw : ∀ i, y (pos i) = x i) (inv : ∀ i, y (neg i) = !x i)
    (bits : ∀ b, y (lit b) = b) (i : Fin (packLength R n m)) :
    y (wire R d pos neg lit i.val) = pack R d x m i := by
  refine Eq.trans ?_ (in_word (pack R d x m) i.isLt)
  unfold wire
  if early : i.val < headSize R then
    rw [dite_eq_left early]
    exact (bits _).trans
      ((stream_left (headerWord R d) (encode x m) early).trans (in_word _ early)).symm
  else
    rw [dite_eq_right early]
    obtain ⟨j,eq⟩ := difference (Nat.le_of_not_lt early)
    have inside : j < width n m :=
      Nat.lt_of_add_lt_add_left (Nat.lt_of_le_of_lt (Nat.le_of_eq eq.symm) i.isLt)
    rw [eq,minus_left]
    exact (slot_value raw inv bits _ _).trans
      ((stream_right (headerWord R d) (encode x m) inside).trans (in_word _ inside)).symm


end PNP.Pure.Tape.Universal.PackCost

#print axioms PNP.Pure.Tape.Universal.PackCost.slot_value
#print axioms PNP.Pure.Tape.Universal.PackCost.wire_value
