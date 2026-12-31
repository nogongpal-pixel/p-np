import PNP.PureETimeBase
import PNP.PureExPad

/-!
# Exponential padding from P to E

For each fixed positive divisor, the preimage uses the same padded
encoding as Transfer.preimage. The clock accounts for the physical
preparation of the suffix and for the simulation on triples. Taking
the divisor to be one gives the exact suffix length 2^n.
-/

namespace PNP.Pure.Tape.TraceBound

open PNP.Pure.Tape.Pad

variable {d : Nat} {p T : Nat → Nat} {F : Family}

theorem ExpBound.div_power (hd : 0 < d) : ExpBound (fun n => 2^(n/d)) :=
  ⟨1,0,fun n => Nat.pow_le_pow_right (Nat.zero_lt_succ 1)
    (Nat.le_trans (ExPad.div_le hd n) (Nat.le_of_eq (Nat.one_mul n).symm))⟩

theorem ExpBound.padded_clock (len : ExpBound p) (time : Poly T) :
    ExpBound (fun n => 7*(n+p n+1)^2 + Triples.clock T p n) :=
  have cost : Poly (fun m => 7*(m+1)^2 + (T (3*m) + 1)) :=
    ((Poly.constant 7).mul ((Poly.variableN.add (.constant 1)).power 2)).add
      ((time.compose ((Poly.constant 3).mul Poly.variableN)).add (.constant 1))
  (input.add len).compose cost

theorem in_e_of_scaled_padding (h : InP F) (hd : 0 < d) :
    InE (Transfer.preimage F (fun n => 2^(n/d))) := by
  obtain ⟨Q,Γ,M,T,time,ok⟩ := h
  have run := Triples.works M ok (fun n => 2^(n/d))
  have check := ExPad.quadratic_decides hd (Triples.packed M) (Triples.extra M) run
  exact InE.of_decides _ ((ExpBound.div_power hd).padded_clock time) check

theorem in_e_of_padded (h : InP F) :
    InE (Transfer.preimage F (fun n => 2^n)) := by
  apply (in_e_of_scaled_padding h (Nat.zero_lt_succ 0)).change
  intro n x
  have one : n/1 = n := ExPad.div_count (r := 0) (Nat.zero_lt_succ 0) (Nat.one_mul n).symm
  change F (Lift.width n (2^n)) (Lift.encode x (2^n)) ↔
    F (Lift.width n (2^(n/1))) (Lift.encode x (2^(n/1)))
  rw [one]

end PNP.Pure.Tape.TraceBound

#print axioms PNP.Pure.Tape.TraceBound.ExpBound.div_power
#print axioms PNP.Pure.Tape.TraceBound.ExpBound.padded_clock
#print axioms PNP.Pure.Tape.TraceBound.in_e_of_scaled_padding
#print axioms PNP.Pure.Tape.TraceBound.in_e_of_padded
