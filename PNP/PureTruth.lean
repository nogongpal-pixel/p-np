import PNP.PureTruthTransfer
import PNP.PureTraceExponential

/-!
# An exponential lower bound conditional on the exponential cone

The denominator d is a single positive integer fixed before the input
length. The final inequality uses K = 12*d at all sufficiently large m.
It concerns one fixed language, with no per-length choice of a header.
-/

namespace PNP.Pure.Tape.TraceBound

variable {d m n v : Nat}

theorem truth_double (hd : 0 < d) (large : d ≤ n) :
    n < d * ((n+n)/d) := by
  have long : n+d < d * ((n+n)/d) + d :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left large n) (Pad.ExPad.div_bounds hd (n+n)).2
  exact Nat.lt_of_add_lt_add_right long

theorem truth_ratio (hd : 0 < d) (late : 12*d ≤ m) :
    m < ((m/12+m/12)/d) * (12*d) := by
  have big : d ≤ m/12 := (Pad.ExPad.div_iff (Nat.zero_lt_succ 11)).mpr late
  have low := truth_double hd big
  have high := (Pad.ExPad.div_bounds (Nat.zero_lt_succ 11) m).2
  rw [Nat.mul_comm _ (12*d), reassociate]
  exact Nat.lt_of_lt_of_le high (Nat.mul_le_mul_left 12 low)

theorem truth_power (hd : 0 < d) (late : 12*d ≤ m) (size : 2^((m/12+m/12)/d) < v) :
    2^m < v^(12*d) := by
  have up := Nat.pow_le_pow_right (Nat.zero_lt_succ 1) (truth_ratio hd late)
  have bet := Nat.lt_of_lt_of_le (Binary.endpoint_lt m) up
  exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_eq bet (Vote.power_power _ _ _).symm)
    (Nat.pow_le_pow_left (Nat.le_of_lt size) _)

theorem raw_exponential (hd : 0 < d) (h : Cone (fun n => 2^((n+n)/d))) :
    ∃ (Q Γ : Type) (M : Machine Q Γ) (R : Nat), Legal M R ∧ Exponential (Raw M R) := by
  obtain ⟨Q, Γ, M, R, H, legal, each⟩ := raw_eventually h
  refine ⟨Q, Γ, M, R, legal, 12*d, H+12*d, Nat.mul_pos (Nat.zero_lt_succ 11) hd, ?_⟩
  intro m late p solves
  exact truth_power hd (Nat.le_trans (Nat.le_add_left _ _) late)
    (each m (Nat.le_trans (Nat.le_add_right _ _) late) p solves)

end PNP.Pure.Tape.TraceBound

#print axioms PNP.Pure.Tape.TraceBound.truth_double
#print axioms PNP.Pure.Tape.TraceBound.truth_ratio
#print axioms PNP.Pure.Tape.TraceBound.truth_power
#print axioms PNP.Pure.Tape.TraceBound.raw_exponential
