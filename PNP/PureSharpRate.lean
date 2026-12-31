import PNP.PureSharpThreshold

/-!
# Keeping the address exponent for any fixed linear surplus

The conversion from a lower bound at 2^l to a lower bound for words
of length m uses m < (l+1)*scale d. Retaining the additive one gives
an explicit multiplicative loss in the base, independent of m.
-/

namespace PNP.Pure.Tape.TraceBound.Sharp

variable {s : Nat → Nat} {d m p B D H : Nat}

theorem exact_scale : 2^m < (2^level d m * 2)^scale d := by
  have low := Nat.lt_of_lt_of_le (Binary.endpoint_lt m)
    (Nat.pow_le_pow_right (Nat.zero_lt_succ _) (level_bounds d m).2)
  exact Nat.lt_of_lt_of_eq low (Vote.power_power 2 (level d m+1) (scale d)).symm

theorem scale_loss (low : 2^level d m ≤ p^D*B)
    (large : (B*2)^scale d ≤ p) :
    2^m < (p^D*(B*2))^scale d ∧ 2^m < p^(D*scale d+1) := by
  have twice := Nat.mul_le_mul_right 2 low
  rw [reassociate] at twice
  have cost := Nat.lt_of_lt_of_le (exact_scale (d := d) (m := m))
    (Nat.pow_le_pow_left twice (scale d))
  refine ⟨cost,?_⟩
  rw [Vote.prod_power,Vote.power_power] at cost
  exact Nat.lt_of_lt_of_le cost (Nat.mul_le_mul_left _ large)

def Rate (B D : Nat) : Prop :=
  ∃ (Q Γ : Type) (M : Machine Q Γ) (R d H : Nat), Timely M ∧ Legal M R ∧ 0 < d ∧
    ∀ m, H ≤ m → ∀ p : Program (Fin m), Solves p (addresses M R d m) →
      2^m < (p.size^D*(B*2))^scale d ∧ 2^m < p.size^(D*scale d+1)

theorem sharp_rate (h : PolyCone s)
    (amount : ∀ l, H ≤ l → ∃ b, AtLeast s l b ∧ 2^l ≤ (b+1)^D*B) :
    Rate B D := by
  obtain ⟨Q,Γ,M,R,d,J,timely,legal,pd,hard⟩ := residual h
  let K := (B*2)^scale d
  refine ⟨Q,Γ,M,R,d,J+(H+K)*scale d,timely,legal,pd,?_⟩
  intro m long p ok
  have len := level_large (Nat.le_trans (Nat.le_add_left _ _) long)
  obtain ⟨b,budget,growth⟩ := amount _ (Nat.le_trans (Nat.le_add_right _ _) len)
  have low := hard _ (Nat.le_trans (Nat.le_add_right _ _) long) p ok b budget
  have below : b+1 ≤ p.size := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) low
  have big := Nat.mul_le_mul_left (level d m) pd
  rw [Nat.mul_one] at big
  have cap := Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) len) big
  have used : K ≤ level d m*d + level d m*d+b := Nat.le_trans cap
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ b))
  exact scale_loss (Nat.le_trans growth
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left below D)))
      (Nat.le_trans used (Nat.le_of_lt low))

theorem slope_rate (positive : 0 < B) (h : PolyCone s)
    (slope : ∀ n, H ≤ n → B*(n+n)+n ≤ B*s n) : Rate B 1 := by
  apply sharp_rate (H := H) h
  intro l long
  have late := Nat.le_trans long (Nat.le_of_succ_le (Catalogue.high_enough l))
  have premise := slope (2^l) late
  have room := Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_add_right _ _) premise) positive
  obtain ⟨b,eq⟩ := Nat.le.dest room
  refine ⟨b,Nat.le_of_eq eq,?_⟩
  rw [← eq,Nat.mul_add B (2^l + 2^l) b] at premise
  have low : 2^l ≤ B*b := Nat.le_of_not_lt fun short =>
    Nat.not_le_of_lt (Nat.add_lt_add_left short _) premise
  rw [Nat.mul_comm B] at low
  exact Nat.le_trans low (Nat.mul_le_mul_right _
    (Nat.le_trans (Nat.le_succ b) (Nat.le_of_eq (Nat.one_mul (b+1)).symm)))

theorem Rate.hard (h : Rate B D) : HardRecords := by
  obtain ⟨Q,Γ,M,R,d,H,timely,legal,pd,each⟩ := h
  exact ⟨Q,Γ,M,R,d,timely,legal,pd,D*scale d+1,H,Nat.zero_lt_succ _,
    fun m long p ok => (each m long p ok).2⟩

end PNP.Pure.Tape.TraceBound.Sharp

#print axioms PNP.Pure.Tape.TraceBound.Sharp.exact_scale
#print axioms PNP.Pure.Tape.TraceBound.Sharp.scale_loss
#print axioms PNP.Pure.Tape.TraceBound.Sharp.sharp_rate
#print axioms PNP.Pure.Tape.TraceBound.Sharp.slope_rate
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Rate.hard
