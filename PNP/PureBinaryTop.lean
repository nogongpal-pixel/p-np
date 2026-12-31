import PNP.PureBinaryDigits

/-!
# Equality, zero and the inclusive upper endpoint

Only one high bit and the lower n bits need to be read. The endpoints
0 and 2^n remain distinct for the one-bit field at n = 0.
-/

namespace PNP.Pure.Tape.TraceBound.Binary

open PNP.Pure.Tape.Lift

variable {M i j n k q : Nat} {z : Word M}

theorem equal_iff :
    Equal z n i j ↔ ∀ k, k ≤ n → stream z (i+k) = stream z (j+k) :=
  have eq := num_eq (k := n+1) (f := fun k => stream z (i+k)) (g := fun k => stream z (j+k))
  ⟨fun h k hk => eq.mp h k (Nat.lt_succ_of_le hk),
   fun h => eq.mpr fun k hk => h k (Nat.le_of_lt_succ hk)⟩

theorem zero_iff :
    value (a z i n) = 0 ↔ ∀ j, j ≤ n → stream z (i+j) = false := by
  constructor
  · intro eq j hj
    exact (dig_at z i hj).symm.trans ((congrArg (fun v => dig v j) eq).trans (dig_zero j))
  · intro h
    exact val_at (Nat.zero_le _) fun j hj => (h j hj).trans (dig_zero j).symm

theorem endpoint_high (n : Nat) : dig (2^n) n = true := by
  induction n with
  | zero => rfl
  | succ n ih => exact (dig_push_next (2^n) false n).trans ih

theorem endpoint_low (lt : j < n) : dig (2^n) j = false := by
  induction n generalizing j with
  | zero => exact (Nat.not_lt_zero _ lt).elim
  | succ n ih =>
    cases j with
    | zero => exact dig_push_zero (2^n) false
    | succ j => exact (dig_push_next (2^n) false j).trans (ih (Nat.lt_of_succ_lt_succ lt))

theorem below_iff (lt : q < 2^(n+1)) : q < 2^n ↔ dig q n = false := by
  induction n generalizing q with
  | zero =>
    have le : q ≤ 1 := Nat.le_of_lt_succ lt
    rcases Nat.lt_or_eq_of_le le with low | eq
    · have eq := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ low)
      subst q
      exact ⟨fun _ => rfl,fun _ => low⟩
    · subst q
      exact ⟨fun h => (Nat.lt_irrefl 1 h).elim,fun h => (Bool.false_ne_true h.symm).elim⟩
  | succ n ih =>
    obtain ⟨i,b,rfl⟩ := split_bit q
    rw [dig_push_next]
    have smaller := ih (tail_lt lt)
    exact ⟨fun h => smaller.mp (tail_lt h),fun h => push_lt (smaller.mpr h) b⟩

theorem atTop_iff :
    AtTop z n i ↔ stream z (i+n) = true ∧ ∀ j, j < n → stream z (i+j) = false := by
  constructor
  · intro eq
    have read : ∀ j, j ≤ n → stream z (i+j) = dig (2^n) j :=
      fun j hj => (dig_at z i hj).symm.trans (congrArg (fun v => dig v j) eq)
    exact ⟨(read n (Nat.le_refl _)).trans (endpoint_high n),
      fun j hj => (read j (Nat.le_of_lt hj)).trans (endpoint_low hj)⟩
  · intro bits
    apply val_at (Nat.le_refl _)
    intro j hj
    rcases Nat.lt_or_eq_of_le hj with lt | eq
    · exact (bits.2 _ lt).trans (endpoint_low lt).symm
    · subst j
      exact bits.1.trans (endpoint_high _).symm

theorem leTop_iff :
    LeTop z n i ↔ stream z (i+n) = false ∨ AtTop z n i := by
  have below := below_iff (value_lt (a z i n))
  have digit := dig_at z i (Nat.le_refl n)
  constructor
  · intro h
    rcases Nat.lt_or_eq_of_le h with lt | eq
    · exact .inl (digit.symm.trans (below.mp lt))
    · exact .inr eq
  · intro h
    exact h.elim (fun low => Nat.le_of_lt (below.mpr (digit.trans low))) (fun eq => Nat.le_of_eq eq)

end PNP.Pure.Tape.TraceBound.Binary

#print axioms PNP.Pure.Tape.TraceBound.Binary.equal_iff
#print axioms PNP.Pure.Tape.TraceBound.Binary.zero_iff
#print axioms PNP.Pure.Tape.TraceBound.Binary.endpoint_high
#print axioms PNP.Pure.Tape.TraceBound.Binary.endpoint_low
#print axioms PNP.Pure.Tape.TraceBound.Binary.below_iff
#print axioms PNP.Pure.Tape.TraceBound.Binary.atTop_iff
#print axioms PNP.Pure.Tape.TraceBound.Binary.leTop_iff
