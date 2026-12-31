import PNP.PurePeakLayout

/-!
# Addresses on the padded word and extensions of its prefix
-/

namespace PNP.Pure.Tape.Peak

open TraceBound Universal Lift

variable {N n m s t i j k a b : Nat}

variable {L M U W : Nat} {z : Word N} {v : Word M} {x : Word n}


def Reads (x : Word n) (z : Word N) := Gap z n ∧ Echo z x

theorem Reads.further (r : Reads x z) (room : 3*n+2 < N)
    (same : ∀ i, i < N → stream v i = stream z i) : Reads x v := by
  have tag : ∀ i, i ≤ n → 3*i+2 < N := fun _ le => Nat.lt_of_le_of_lt
    (Nat.add_le_add_right (Nat.mul_le_mul_left 3 le) 2) room
  exact ⟨⟨(same _ room).trans r.1.1,fun i hi =>
      (same _ (tag i (Nat.le_of_lt hi))).trans (r.1.2 i hi)⟩,
    fun i hi => (same _ (Nat.le_of_succ_le (tag i (Nat.le_of_lt hi)))).trans (r.2 i hi)⟩

theorem encoded (x : Word n) (pos : 0 < t) : Reads x (encode x t) :=
  ⟨encoded_gap x pos,fun _ hi => (ordinary x t hi).1⟩

theorem encoded_room (n : Nat) (pos : 0 < t) : 3*n+2 < width n t :=
  full_tag (Nat.le_refl _) (Nat.lt_add_of_pos_right pos)

theorem address_iff (r : Reads x z) (hn : n ≤ L) (hi : i < 2^n)
    (ht : 2^n ≤ L) (sheet : Binary.Good z (sheetAt L) L) :
    Address z L n i ↔ value x = i := by
  have column : i ≤ L+L := Nat.le_trans (Nat.le_of_lt hi)
    (Nat.le_trans ht (Nat.le_add_right _ _))
  have bit := fun j (hj : j < n) =>
    Binary.good_bits sheet column (Nat.le_trans (Nat.le_of_lt hj) hn)
  constructor
  · intro ok
    have same : ∀ j, j < n → stream x j = dig i j :=
      fun j hj => (r.2 j hj).symm.trans ((ok j hj).trans (bit j hj))
    have first : value x = Binary.num n (stream x) := by
      have g := (Binary.num_eq (k := n) (f := dig (value x)) (g := stream x)).mpr
        (fun j _ => dig_value x j)
      exact (Binary.value_dig _ _ (value_lt x)).symm.trans g
    exact first.trans (((Binary.num_eq (k := n)).mpr same).trans (Binary.value_dig n i hi))
  · intro eq j hj
    subst i
    exact (r.2 j hj).trans ((dig_value x j).symm.trans (bit j hj).symm)

theorem positive_iff (r : Reads x z) (hn : n ≤ L) (ht : 2^n ≤ L)
    (sheet : Binary.Good z (sheetAt L) L) {f : Bits} (w : Gate.Writes z L (2^n) f) :
    Positive z L n (2^n) ↔ f (value x) = true := by
  constructor
  · rintro ⟨i,hi,address,yes⟩
    have eq := (address_iff r hn hi ht sheet).mp address
    exact (congrArg f eq).trans ((w i hi).symm.trans yes)
  · intro yes
    exact ⟨_,value_lt x,(address_iff r hn (value_lt x) ht sheet).mpr rfl,
      (w _ (value_lt x)).trans yes⟩

theorem dimension (r : Reads x z) (bound : L = width n (2^n))
    (ok : Offer z L m t s) : m = n ∧ t = 2^n := by
  have same := gap_equal ok.2.1 r.1
  subst m
  exact ⟨rfl,width_inj (ok.1.trans bound)⟩

theorem First.move (one : First z b s) (inside : s < k)
    (equal : ∀ j, j < k → stream v (b+j) = stream z (b+j)) : First v b s :=
  ⟨(equal s inside).trans one.1,
    fun i lt => (equal i (Nat.lt_trans lt inside)).trans (one.2 i lt)⟩

end PNP.Pure.Tape.Peak

#print axioms PNP.Pure.Tape.Peak.Reads.further
#print axioms PNP.Pure.Tape.Peak.encoded
#print axioms PNP.Pure.Tape.Peak.encoded_room
#print axioms PNP.Pure.Tape.Peak.address_iff
#print axioms PNP.Pure.Tape.Peak.positive_iff
#print axioms PNP.Pure.Tape.Peak.dimension
#print axioms PNP.Pure.Tape.Peak.First.move
