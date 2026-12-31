import PNP.PureActualEquivalence
import PNP.PureTruthTransfer

/-!
# The missing-mark characterization for raw bit queries

At all lengths m at least six the six fields fit, including the case
m/12 = 0. Padding by 2^m supplies the necessary execution window.
-/

namespace PNP.Pure.Tape.TraceBound.Actual

open PNP.Pure.Tape.Universal

variable {Q Γ : Type} {M : Machine Q Γ} {R m : Nat}

theorem six_fields (long : 6 ≤ m) : 6*(m/12+1) ≤ m := by
  rcases Nat.lt_or_eq_of_le (Nat.zero_le (m/12)) with pos | eq
  · exact truth_room pos
  · rw [← eq]
    exact long

theorem address_room (R : Nat) (long : 6 ≤ m) :
    2^(m/12+1) ≤ packLength R m (2^m) :=
  Nat.le_trans (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) (field_length (six_fields long)))
    (Nat.le_trans (Nat.le_add_left _ _) (pack_bound R m (2^m)))

theorem missing_iff (legal : Legal M R) (y : Word m) (long : 6 ≤ m) :
    let L := packLength R m (2^m)
    let u := pack R (Index.describe M) y (2^m)
    (∃ f : Word (certSize L + Binary.span L),
      Binary.Good (append u f) (L+certSize L) L ∧
      Absent.Good (append u f) L R (m/12) ∧
      Absent.Missing (append u f) L R (L+certSize L) (m/12)) ↔
        ¬Raw M R m y :=
  packed_iff legal y (six_fields long) (address_room R long)

end PNP.Pure.Tape.TraceBound.Actual

#print axioms PNP.Pure.Tape.TraceBound.Actual.six_fields
#print axioms PNP.Pure.Tape.TraceBound.Actual.address_room
#print axioms PNP.Pure.Tape.TraceBound.Actual.missing_iff
