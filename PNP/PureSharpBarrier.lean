import PNP.PureSharpLimit
import PNP.PureSharpThreshold

/-!
# The unconditional example cannot reach the stronger premise

The gap between a logarithmic residual and a superlinear address
bound is real for the sweep. For powers of two the upper bound is
2n + 517 log₂ n + 2070, uniformly over all valid input headers.
-/

namespace PNP.Pure.Tape.TraceBound.Sharp

open Universal Window.Loose

variable {s : Nat → Nat} {n l : Nat}

theorem scaled_poly (c D : Nat) : Poly (fun l => (c*l)^D) := by
  induction D with
  | zero => exact .constant 1
  | succ D ih => exact .mul ih (.mul (.constant c) .variableN)

theorem power_above (h : PowerGap s) : AboveLog s := by
  obtain ⟨D,H,_,all⟩ := h
  intro c
  obtain ⟨J,small⟩ := Balance.eventual (scaled_poly c D)
  refine ⟨H+J,?_⟩
  intro l late
  obtain ⟨b,budget,grow⟩ := all l (Nat.le_trans (Nat.le_add_right _ _) late)
  have low : c*l ≤ b := Nat.le_of_not_lt fun lt =>
    Nat.not_le_of_lt grow (Nat.le_trans (Nat.pow_le_pow_left lt D)
      (small l (Nat.le_trans (Nat.le_add_left _ _) late)))
  exact Nat.le_trans (Nat.add_le_add_left low _) budget

theorem dyadic_width (l : Nat) : Scan.width (2^l) = l+1 := by
  have b := Scan.range_width (Nat.two_pow_pos l)
  rw [← next_power] at b
  have le : Scan.width (2^l) ≤ l+1 := Nat.le_of_not_lt fun lt => by
    have high := Nat.pow_le_pow_right (Nat.zero_lt_succ 1) lt
    rw [next_power (l+1)] at high
    exact Nat.not_le_of_lt (Nat.lt_add_of_pos_right (Nat.two_pow_pos _))
      (Nat.le_trans high b.1)
  have ge : l+1 ≤ Scan.width (2^l) := Nat.le_of_not_lt fun lt =>
    Nat.not_le_of_lt b.2 (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) lt)
  exact Nat.le_antisymm le ge

theorem dyadic_ceiling (l : Nat) :
    Scan.ceiling (2^l) = 2^l+2^l+(517*l+2070) := by
  unfold Scan.ceiling
  rw [dyadic_width,Nat.mul_add 517 (l+1) 3,Nat.mul_succ,Nat.add_assoc (2^l+2^l),
    Nat.add_assoc (517*l),Nat.add_assoc (517*l)]

def SweepLower (s : Nat → Nat) :=
  ∃ H, ∀ n, H ≤ n → ∃ x : Word n, Starts (code Scan.machine 5) x ∧ Hard x 5 (s n)

theorem no_surplus (h : SweepLower s) : ¬AboveLog s := by
  obtain ⟨H,all⟩ := h
  intro growth
  obtain ⟨J,grows⟩ := growth 518
  let l := H+J+2070
  have high : 2070 ≤ l := Nat.le_add_left _ _
  have enough : H+J ≤ l := Nat.le_add_right _ _
  have n : l ≤ 2^l := Nat.le_of_succ_le (power_large _)
  obtain ⟨x,start,hard⟩ := all (2^l) (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) enough) n)
  have large := Nat.le_trans (by decide : 5 ≤ 2070) (Nat.le_trans high n)
  obtain ⟨p,cost,ok⟩ := Scan.shared_upper large
  have bound := grows l (Nat.le_trans (Nat.le_add_left _ _) enough)
  rw [dyadic_ceiling] at cost
  unfold AtLeast at bound
  rw [Nat.succ_mul 517] at bound
  exact Nat.not_le_of_lt (hard p (ok x start))
    (Nat.le_trans cost (Nat.le_trans
      (Nat.add_le_add_left (Nat.add_le_add_left high _) _) bound))

theorem no_power (h : SweepLower s) : ¬PowerGap s :=
  fun gap => no_surplus h (power_above gap)

theorem achieved : SweepLower Scan.budget := by
  refine ⟨headSize 5+5,?_⟩
  intro n hn
  have start := standard_starts (code Scan.machine 5) (Nat.le_trans (Nat.le_add_right _ _) hn)
  exact ⟨_,start,((Scan.sandwich (Nat.le_trans (Nat.le_add_left _ _) hn)).1 _ start).2.2⟩

theorem strict_gap : PolyCone Scan.budget ∧ ¬AboveLog Scan.budget ∧ ¬PowerGap Scan.budget :=
  ⟨Scan.sweep_cone,no_surplus achieved,no_power achieved⟩

end PNP.Pure.Tape.TraceBound.Sharp

#print axioms PNP.Pure.Tape.TraceBound.Sharp.scaled_poly
#print axioms PNP.Pure.Tape.TraceBound.Sharp.power_above
#print axioms PNP.Pure.Tape.TraceBound.Sharp.dyadic_width
#print axioms PNP.Pure.Tape.TraceBound.Sharp.dyadic_ceiling
#print axioms PNP.Pure.Tape.TraceBound.Sharp.no_surplus
#print axioms PNP.Pure.Tape.TraceBound.Sharp.no_power
#print axioms PNP.Pure.Tape.TraceBound.Sharp.achieved
#print axioms PNP.Pure.Tape.TraceBound.Sharp.strict_gap
