import PNP.PureBinaryData

/-!
# Exact readout of a binary field

The forward and reverse implications for digit equality only use pointwise
comparisons. No equality between functions is needed.
-/

namespace PNP.Pure.Tape.TraceBound.Binary

variable {M i k n q : Nat} {f g : Nat → Bool} {z : Word M}

def num (k : Nat) (f : Nat → Bool) : Nat :=
  value (fun j : Fin k => f j.val)

def rest (f : Nat → Bool) (j : Nat) := f (j+1)

theorem num_succ (k : Nat) (f : Nat → Bool) :
    num (k+1) f = push (num k (rest f)) (f 0) := rfl

theorem num_dig (f : Nat → Bool) {j : Nat} (lt : j < k) :
    dig (num k f) j = f j :=
  (dig_value (fun r : Fin k => f r.val) j).trans (Lift.in_word _ lt)

theorem num_eq : num k f = num k g ↔ ∀ j, j < k → f j = g j := by
  constructor
  · intro eq j lt
    exact (num_dig f lt).symm.trans
      ((congrArg (fun v => dig v j) eq).trans (num_dig g lt))
  · intro same
    induction k generalizing f g with
    | zero => rfl
    | succ k ih =>
      have tail : num k (rest f) = num k (rest g) :=
        ih fun j lt => same (j+1) (Nat.succ_lt_succ lt)
      rw [num_succ,num_succ,tail,same 0 (Nat.zero_lt_succ k)]

theorem plus_one (i : Nat) : push i true + 1 = push (i+1) false :=
  (Nat.succ_mul i 2).symm

theorem split_bit (q : Nat) : ∃ i b, q = push i b := by
  induction q with
  | zero => exact ⟨0,false,rfl⟩
  | succ q ih =>
    obtain ⟨i,b,rfl⟩ := ih
    cases b with
    | false => exact ⟨i,true,rfl⟩
    | true => exact ⟨i+1,false,plus_one i⟩

theorem tail_lt {i r : Nat} {b : Bool} (lt : push i b < r*2) : i < r :=
  Nat.lt_of_not_ge fun le =>
    Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_right 2 le)
      (Nat.le_add_right _ (if b then 1 else 0))) lt

theorem value_dig (k q : Nat) (lt : q < 2^k) :
    value (fun j : Fin k => dig q j.val) = q := by
  induction k generalizing q with
  | zero => exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt)).symm
  | succ k ih =>
    obtain ⟨i,b,rfl⟩ := split_bit q
    have same : num k (rest (dig (push i b))) = num k (dig i) :=
      num_eq.mpr (fun j _ => dig_push_next i b j)
    have tail : num k (rest (dig (push i b))) = i := same.trans (ih i (tail_lt lt))
    change num (k+1) (dig (push i b)) = _
    rw [num_succ,tail,dig_push_zero]

theorem endpoint_lt (n : Nat) : 2^n < 2^(n+1) :=
  Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_right (Nat.pow_pos (Nat.zero_lt_succ 1)))
    (Nat.mul_two _).symm

theorem val_at (le : q ≤ 2^n) (bits : ∀ j, j ≤ n → Lift.stream z (i+j) = dig q j) :
    value (a z i n) = q :=
  have same : num (n+1) (fun j => Lift.stream z (i+j)) = num (n+1) (dig q) :=
    num_eq.mpr (fun j hj => bits j (Nat.le_of_lt_succ hj))
  same.trans (value_dig _ _ (Nat.lt_of_le_of_lt le (endpoint_lt n)))

theorem dig_at (z : Word M) (i : Nat) {j : Nat} (hj : j ≤ n) :
    dig (value (a z i n)) j = Lift.stream z (i+j) :=
  (dig_value _ _).trans (Lift.in_word _ (Nat.lt_succ_of_le hj))

end PNP.Pure.Tape.TraceBound.Binary

#print axioms PNP.Pure.Tape.TraceBound.Binary.num_succ
#print axioms PNP.Pure.Tape.TraceBound.Binary.num_dig
#print axioms PNP.Pure.Tape.TraceBound.Binary.num_eq
#print axioms PNP.Pure.Tape.TraceBound.Binary.plus_one
#print axioms PNP.Pure.Tape.TraceBound.Binary.split_bit
#print axioms PNP.Pure.Tape.TraceBound.Binary.tail_lt
#print axioms PNP.Pure.Tape.TraceBound.Binary.value_dig
#print axioms PNP.Pure.Tape.TraceBound.Binary.endpoint_lt
#print axioms PNP.Pure.Tape.TraceBound.Binary.val_at
#print axioms PNP.Pure.Tape.TraceBound.Binary.dig_at
