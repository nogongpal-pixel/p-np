import PNP.PureEncoding
import PNP.PureUniformPins

/-!
# Binary addresses for circuit descriptions of tableau proofs

There are six fields of n+1 bits each. In the cell coordinate, restricting
the address to twice a k-bit value uses only input wires and constants.
The restriction therefore preserves gate and inverter counts exactly.
-/

namespace PNP.Pure.Tape.TraceBound

open PNP.Pure.Tape.Universal

abbrev Pin (n : Nat) := Fin 6 × Fin (n+1)

def dig : Nat → Nat → Bool
  | v,0 => (readDigit 1 v).2 == 1
  | v,j+1 => dig (readDigit 1 v).1 j

theorem dig_zero : ∀ j, dig 0 j = false
  | 0 => rfl
  | j+1 => dig_zero j

def push (i : Nat) (b : Bool) := Universal.put 1 i (if b then 1 else 0)

theorem read_push (i : Nat) (b : Bool) :
    readDigit 1 (push i b) = (i,if b then 1 else 0) := by
  cases b
  · exact read_put _ (Nat.zero_le _)
  · exact read_put _ (Nat.le_refl _)

theorem dig_push_zero (i : Nat) (b : Bool) : dig (push i b) 0 = b := by
  change ((readDigit 1 (push i b)).2 == 1) = b
  rw [read_push]
  cases b <;> rfl

theorem dig_push_next (i : Nat) (b : Bool) (j : Nat) :
    dig (push i b) (j+1) = dig i j := by
  change dig (readDigit 1 (push i b)).1 j = _
  rw [read_push]

def value : {k : Nat} → Word k → Nat
  | 0,_ => 0
  | k+1,x => push (value (fun i : Fin k => x i.succ)) (x ⟨0,Nat.zero_lt_succ _⟩)

variable {n k : Nat}

theorem push_lt {i j : Nat} (lt : i < j) (b : Bool) : push i b < j * 2 :=
  put_below (R := 1) (j := if b then 1 else 0) lt
    (by cases b <;> decide)

theorem value_lt (x : Word k) : value x < 2^k := by
  induction k with
  | zero => exact Nat.zero_lt_succ _
  | succ k ih =>
    exact push_lt (ih (fun i => x i.succ)) (x ⟨0,Nat.zero_lt_succ k⟩)

theorem cell_room (x : Word k) (h : k < n) (b : Bool) : push (value x) b < 2^n :=
  Nat.lt_of_lt_of_le (push_lt (value_lt x) b)
    (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) h)

theorem outside (x : Word k) (j : Nat) (hi : ¬ j < k) : Lift.stream x j = false :=
  dite_eq_right hi

theorem dig_value (x : Word k) (j : Nat) : dig (value x) j = Lift.stream x j := by
  induction k generalizing j with
  | zero => exact (dig_zero j).trans (outside x j (Nat.not_lt_zero _)).symm
  | succ k ih =>
    cases j with
    | zero => exact (dig_push_zero _ _).trans (Lift.in_word x (Nat.zero_lt_succ _)).symm
    | succ j =>
      let w : Word k := fun i => x i.succ
      refine (dig_push_next (value w) _ _).trans ((ih w j).trans ?_)
      if lo : j < k then
        exact (Lift.in_word w lo).trans (Lift.in_word x (Nat.succ_lt_succ lo)).symm
      else
        have high : ¬j+1 < k+1 := fun h => lo (Nat.lt_of_succ_lt_succ h)
        exact (dite_eq_right lo).trans (outside x _ high).symm

def field (tag t a b w : Nat) : Nat → Nat
  | 0 => tag
  | 1 => t
  | 3 => a
  | 4 => b
  | _ => w

def address (n tag t i a b w : Nat) : Input (Pin n) :=
  fun r => dig (if r.1.val = 2 then i else field tag t a b w r.1.val) r.2.val

def decode (p : Program (Pin n)) : Table :=
  fun tag t i a b w => output p (address n tag t i a b w)

def literal (k : Nat) : Bool → Option (Option (Fin k))
  | false => some none
  | true => none

def operand (k : Nat) : Nat → Option (Option (Fin k))
  | 0 => literal k false
  | j+1 => if h : j < k then some (some ⟨j,h⟩) else literal k false

def connect (k t a : Nat) (r : Pin n) :=
  if r.1.val = 2 then operand k r.2.val
  else literal k (dig (field 3 t a 0 0 r.1.val) r.2.val)

theorem literal_ok (x : Word k) : ∀ b, extend (extend x false) true (literal k b) = b
  | false => rfl
  | true => rfl

theorem operand_ok (x : Word k) (j : Nat) :
    extend (extend x false) true (operand k j) = dig (push (value x) false) j := by
  cases j with
  | zero => exact (dig_push_zero _ _).symm
  | succ j =>
    rw [dig_push_next,dig_value]
    if h : j < k then
      exact (congrArg (extend (extend x false) true) (dite_eq_left h)).trans
        (Lift.in_word x h).symm
    else
      exact (congrArg (extend (extend x false) true) (dite_eq_right h)).trans
        (outside x _ h).symm

theorem connect_ok (x : Word k) (t a : Nat) (r : Pin n) :
    extend (extend x false) true (connect k t a r) =
      address n 3 t (push (value x) false) a 0 0 r := by
  unfold connect address
  if eq : r.1.val = 2 then
    rw [ite_eq_left eq,ite_eq_left eq]
    exact operand_ok _ _
  else
    rw [ite_eq_right eq,ite_eq_right eq]
    exact literal_ok _ _

theorem restrict_cell (p : Program (Pin n)) (k t a : Nat) :
    ∃ q : Program (Fin k), q.size = p.size ∧ q.negs = p.negs ∧
      ∀ x : Word k, output q x = decode p 3 t (push (value x) false) a 0 0 := by
  obtain ⟨q,size,negs,_,eval⟩ := Uniform.Pins.move p (connect k t a) (literal k)
  exact ⟨.const false (.const true q),size,negs,fun x =>
    eval _ (extend (extend x false) true) (connect_ok x t a) (literal_ok x)⟩


end PNP.Pure.Tape.TraceBound

#print axioms PNP.Pure.Tape.TraceBound.dig_zero
#print axioms PNP.Pure.Tape.TraceBound.read_push
#print axioms PNP.Pure.Tape.TraceBound.dig_push_zero
#print axioms PNP.Pure.Tape.TraceBound.dig_push_next
#print axioms PNP.Pure.Tape.TraceBound.push_lt
#print axioms PNP.Pure.Tape.TraceBound.value_lt
#print axioms PNP.Pure.Tape.TraceBound.cell_room
#print axioms PNP.Pure.Tape.TraceBound.outside
#print axioms PNP.Pure.Tape.TraceBound.dig_value
#print axioms PNP.Pure.Tape.TraceBound.literal_ok
#print axioms PNP.Pure.Tape.TraceBound.operand_ok
#print axioms PNP.Pure.Tape.TraceBound.connect_ok
#print axioms PNP.Pure.Tape.TraceBound.restrict_cell
