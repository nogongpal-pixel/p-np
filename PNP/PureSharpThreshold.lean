import PNP.PureSharpResidual

/-!
# Two different scales of circuit lower bounds

The excess above 2n is measured at the powers of two. Growth faster
than any multiple of the logarithm yields a superlinear bound for a
fixed address language. Any positive power of n gives an exponential
bound. All lengths after a threshold are covered.
-/

namespace PNP.Pure.Tape.TraceBound.Sharp

variable {s : Nat → Nat}

def AboveLog (s : Nat → Nat) :=
  ∀ c, ∃ H, ∀ l, H ≤ l → AtLeast s l (c*l)

def PowerGap (s : Nat → Nat) :=
  ∃ D H, 0 < D ∧ ∀ l, H ≤ l → ∃ b, AtLeast s l b ∧ 2^l < (b+1)^D

def Superlinear (F : Family) :=
  ∀ c, ∃ H, ∀ m, H ≤ m → ∀ p : Program (Fin m), Solves p (F m) → c*m < p.size

def SuperlinearRecords : Prop :=
  ∃ (Q Γ : Type) (M : Machine Q Γ) (R d : Nat),
    Timely M ∧ Legal M R ∧ 0 < d ∧ Superlinear (addresses M R d)

theorem superlinear (h : PolyCone s) (gap : AboveLog s) : SuperlinearRecords := by
  obtain ⟨Q,Γ,M,R,d,H,timely,legal,pd,each⟩ := residual h
  refine ⟨Q,Γ,M,R,d,timely,legal,pd,?_⟩
  intro c
  obtain ⟨J,above⟩ := gap (c*(scale d+scale d))
  refine ⟨H + (J+1)*scale d,?_⟩
  intro m hm p correct
  have long := level_large (Nat.le_trans (Nat.le_add_left _ _) hm)
  have enough := above _ (Nat.le_of_succ_le long)
  have pos := Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) long
  have cost := each _ (Nat.le_trans (Nat.le_add_right _ _) hm) p correct _ enough
  have fit := Nat.mul_le_mul_left c (Nat.le_of_lt (level_ratio pos))
  rw [Nat.mul_comm (level d m),← reassociate] at fit
  exact Nat.lt_of_le_of_lt (Nat.le_trans fit (Nat.le_add_left _ _)) cost

theorem exponential (h : PolyCone s) (gap : PowerGap s) : HardRecords := by
  obtain ⟨Q,Γ,M,R,d,H,timely,legal,pd,each⟩ := residual h
  obtain ⟨D,J,degree,above⟩ := gap
  have large : 0 < scale d := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 5) (Nat.le_add_left _ _)
  refine ⟨Q,Γ,M,R,d,timely,legal,pd,D*(scale d+scale d),H + (J+1)*scale d,
    Nat.mul_pos degree (Nat.lt_of_lt_of_le large (Nat.le_add_right _ _)),?_⟩
  intro m hm p correct
  have long := level_large (Nat.le_trans (Nat.le_add_left _ _) hm)
  obtain ⟨b,enough,power⟩ := above _ (Nat.le_of_succ_le long)
  have pos := Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) long
  have cost := each _ (Nat.le_trans (Nat.le_add_right _ _) hm) p correct b enough
  have needed := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) cost
  have boost := Nat.lt_of_lt_of_le power (Nat.pow_le_pow_left needed D)
  exact Nat.lt_of_lt_of_eq (scaled_power pos boost) (Vote.power_power _ _ _)

theorem gap_of_slope {B H : Nat} (positive : 0 < B)
    (slope : ∀ n, H ≤ n → B*(n+n)+n ≤ B*s n) : PowerGap s := by
  refine ⟨2,H+B*B,by decide,?_⟩
  intro l long
  have late := Nat.le_trans long (Nat.le_of_succ_le (Catalogue.high_enough l))
  have premise := slope (2^l) (Nat.le_trans (Nat.le_add_right _ _) late)
  have room := Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_add_right _ _) premise) positive
  obtain ⟨b,eq⟩ := Nat.le.dest room
  refine ⟨b,Nat.le_of_eq eq,?_⟩
  rw [← eq,Nat.mul_add B (2^l + 2^l) b] at premise
  have above : 2^l ≤ B*b := Nat.le_of_not_lt fun short =>
    Nat.not_le_of_lt (Nat.add_lt_add_left short _) premise
  have lb := Nat.le_trans (Nat.le_add_left _ _) late
  have cap := Nat.le_of_mul_le_mul_left (Nat.le_trans lb above) positive
  have strict : B*b < (b+1)*(b+1) :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self b) positive)
      (Nat.mul_le_mul_right _ (Nat.le_succ_of_le cap))
  have square : (b+1)^2 = (b+1)*(b+1) :=
    congrArg (fun x => x*(b+1)) (Nat.one_mul (b+1))
  exact Nat.lt_of_le_of_lt above (Nat.lt_of_lt_of_eq strict square.symm)

theorem hard_if_slope {B H : Nat} (positive : 0 < B)
    (slope : ∀ n, H ≤ n → B*(n+n)+n ≤ B*s n) (h : PolyCone s) : HardRecords :=
  exponential h (gap_of_slope positive slope)

end PNP.Pure.Tape.TraceBound.Sharp

#print axioms PNP.Pure.Tape.TraceBound.Sharp.superlinear
#print axioms PNP.Pure.Tape.TraceBound.Sharp.exponential
#print axioms PNP.Pure.Tape.TraceBound.Sharp.gap_of_slope
#print axioms PNP.Pure.Tape.TraceBound.Sharp.hard_if_slope
