import PNP.PureTraceFlat

/-!
# Filling all sufficiently large address lengths

A group of 6*(d+1) word positions increases the original parameter by
one. Unused positions are ignored, so the reduction gives a gate bound
at every sufficiently large length.
-/

namespace PNP.Pure.Tape.TraceBound

open PNP.Pure.Tape.Universal

def scale (d : Nat) := d*6+6

def level (d m : Nat) : Nat := (readDigit (d*6+5) m).1

theorem quotient (R m : Nat) : ∃ i j, j ≤ R ∧ m = Universal.put R i j := by
  induction m with
  | zero =>
    refine ⟨0,0,Nat.zero_le _,?_⟩
    unfold Universal.put
    rw [Nat.zero_mul]
  | succ m ih =>
    obtain ⟨i,j,h,rfl⟩ := ih
    cases Nat.lt_or_eq_of_le h with
    | inl lt => exact ⟨i,j+1,lt,rfl⟩
    | inr eq =>
      subst j
      exact ⟨i+1,0,Nat.zero_le _,(Nat.succ_mul i (R+1)).symm⟩

theorem level_bounds (d m : Nat) :
    level d m * scale d ≤ m ∧ m < (level d m + 1)*scale d := by
  obtain ⟨i,j,h,rfl⟩ := quotient (d*6+5) m
  unfold level
  rw [read_put i h]
  exact ⟨Nat.le_add_right _ _,put_below (Nat.lt_succ_self i) h⟩

variable {d m l : Nat}

theorem level_large (len : l*scale d ≤ m) : l ≤ level d m :=
  Nat.le_of_not_lt fun lt =>
    Nat.not_le_of_lt (level_bounds d m).2 (Nat.le_trans (Nat.mul_le_mul_right _ lt) len)

theorem level_room (pos : 0 < level d m) :
    6*(level d m*d+1) ≤ m := by
  apply Nat.le_trans _ (level_bounds d m).1
  unfold scale
  rw [Nat.mul_comm 6,Nat.mul_add _ (d*6) 6,← reassociate]
  rw [Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.le_trans (Nat.le_of_eq (Nat.one_mul 6).symm)
    (Nat.mul_le_mul_right 6 pos)) _

theorem tags_room (pd : 0 < d) (le : 3 ≤ level d m) :
    5 ≤ top (level d m*d+1) := by
  have a := Nat.mul_le_mul_left (level d m) pd
  rw [Nat.mul_one] at a
  exact Nat.le_trans (show 5 ≤ 2^3 by decide)
    (Nat.le_trans (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) (Nat.le_trans le a)) (endpoint_le _))

theorem level_ratio (pos : 0 < level d m) :
    m < level d m * (scale d + scale d) := by
  have room : level d m + 1 ≤ level d m + level d m := Nat.add_le_add_left pos _
  have hit := Nat.lt_of_lt_of_le (level_bounds d m).2 (Nat.mul_le_mul_right _ room)
  have eq : (level d m + level d m) * scale d = level d m * (scale d + scale d) := by
    rw [Nat.mul_comm _ (scale d),Nat.mul_add,Nat.mul_add (level d m),Nat.mul_comm (scale d)]
  exact Nat.lt_of_lt_of_eq hit eq

theorem scaled_power {v : Nat} (pos : 0 < level d m) (large : 2^level d m < v) :
    2^m < v^(scale d + scale d) :=
  have a := Nat.pow_le_pow_right (Nat.zero_lt_succ 1) (level_ratio pos)
  have bound := Nat.lt_of_lt_of_le (Binary.endpoint_lt m) a
  Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_eq bound (Vote.power_power _ _ _).symm)
    (Nat.pow_le_pow_left (Nat.le_of_lt large) _)

end PNP.Pure.Tape.TraceBound

#print axioms PNP.Pure.Tape.TraceBound.quotient
#print axioms PNP.Pure.Tape.TraceBound.level_bounds
#print axioms PNP.Pure.Tape.TraceBound.level_large
#print axioms PNP.Pure.Tape.TraceBound.level_room
#print axioms PNP.Pure.Tape.TraceBound.tags_room
#print axioms PNP.Pure.Tape.TraceBound.level_ratio
#print axioms PNP.Pure.Tape.TraceBound.scaled_power
