import PNP.PureBalanceGap
import PNP.PureCatalogueSize

/-!
# Elementary domination of natural-coefficient polynomials

Start at a power of two. Beyond twice the degree, a unit increment
can at most double the monomial. All bounds are on natural numbers.
-/

namespace PNP.Pure.Balance

open Vote

variable {d n : Nat}

theorem initial (d : Nat) :
    ∃ m, 0 < m ∧ d+d ≤ m ∧ m^d ≤ 2^m := by
  let j := d+d+1
  have first := Catalogue.high_enough d
  have le : j ≤ 2^d+2^d :=
    Nat.le_trans (Nat.le_of_eq (Nat.succ_add d d).symm)
      (Nat.add_le_add first (Nat.le_of_succ_le first))
  have prod : j*d ≤ 2^j := by
    have eq : (2^d+2^d)*2^d = 2^j :=
      (times (Nat.mul_two _).symm rfl).trans <|
      (reassociate _ _ _).trans <| (times rfl (Nat.mul_comm _ _)).trans <|
      (reassociate _ _ _).symm.trans (times (powers _ _ _) rfl)
    exact Nat.le_trans (Nat.mul_le_mul le (Nat.le_of_succ_le first)) (Nat.le_of_eq eq)
  have cap := Nat.le_trans (Nat.le_succ _) (Catalogue.high_enough j)
  exact ⟨2^j, Nat.pow_pos (Nat.zero_lt_succ _), Nat.le_trans (Nat.le_succ _) cap,
    Nat.le_trans (Nat.le_of_eq (power_power _ _ _))
      (Nat.pow_le_pow_right (Nat.zero_lt_succ _) prod)⟩

theorem slow_growth (pos : 0 < n) (le : d+d ≤ n) :
    (n+1)^d ≤ n^d * 2 := by
  obtain ⟨r,len⟩ := difference le
  have eq : d+(d+r) = n := (Nat.add_assoc _ _ _).symm.trans len.symm
  have high : n ≤ (d+r)*2 :=
    Nat.le_trans (Nat.le_of_eq eq.symm) <| Nat.le_trans
      (Nat.add_le_add_right (Nat.le_add_right d r) _) (Nat.le_of_eq (Nat.mul_two _).symm)
  have live : 0 < d+r := by
    cases val : d+r with
    | zero =>
      rw [val, Nat.zero_mul] at high
      exact False.elim (Nat.not_le_of_lt pos high)
    | succ j => exact Nat.zero_lt_succ _
  apply Nat.le_of_mul_le_mul_left _ live
  exact Nat.le_trans (decay eq) <|
    Nat.le_trans (Nat.mul_le_mul_right _ high) <|
      Nat.le_of_eq ((reassociate _ _ _).trans (times rfl (Nat.mul_comm _ _)))

theorem eventual_power (d : Nat) : ∃ m, ∀ n, m ≤ n → n^d ≤ 2^n := by
  obtain ⟨m, pos, room, base⟩ := initial d
  refine ⟨m, ?_⟩
  intro n le
  induction le with
  | refl => exact base
  | step ge ih =>
    exact Nat.le_trans (slow_growth (Nat.lt_of_lt_of_le pos ge) (Nat.le_trans room ge))
      (Nat.mul_le_mul_right _ ih)

theorem eventual {P : Nat → Nat} (h : Poly P) : ∃ m, ∀ n, m ≤ n → P n ≤ 2^n := by
  obtain ⟨d, a, power⟩ := h.eventual
  obtain ⟨b, exp⟩ := eventual_power d
  exact ⟨a+b, fun n le => Nat.le_trans (power n (Nat.le_trans (Nat.le_add_right _ _) le))
    (exp n (Nat.le_trans (Nat.le_add_left _ _) le))⟩

end PNP.Pure.Balance

#print axioms PNP.Pure.Balance.initial
#print axioms PNP.Pure.Balance.slow_growth
#print axioms PNP.Pure.Balance.eventual_power
#print axioms PNP.Pure.Balance.eventual
