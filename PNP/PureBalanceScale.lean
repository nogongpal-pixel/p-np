import PNP.PureBalanceFinite
import PNP.PureBalanceGrowth

/-!
# An exponential budget and exponentially many comparisons

Write K = 2^floor(n/4). Then K^4 ≤ 2^n and K eventually dominates
any natural-coefficient polynomial. A catalogue size parameter S*K
needs at most a polynomial in n and S times K^3 points after allowing
for the number of layers.
-/

namespace PNP.Pure.Balance

open Tape Cycle Vote

variable {k n s u : Nat}

def quarter : Nat → Nat
  | 0 | 1 | 2 | 3 => 0
  | j+4 => quarter j + 1

theorem bracket : ∀ n, quarter n*4 ≤ n ∧ n < (quarter n+1)*4
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | n+4 => by
    have prev := bracket n
    have lo : quarter (n+4)*4 = quarter n*4+4 := Nat.succ_mul _ _
    have hi : (quarter (n+4)+1)*4 = (quarter n+1)*4+4 := Nat.succ_mul _ _
    exact ⟨Nat.le_trans (Nat.le_of_eq lo) (Nat.add_le_add_right prev.1 4),
      Nat.lt_of_lt_of_eq (Nat.add_lt_add_right prev.2 4) hi.symm⟩

def height (n : Nat) := (2^(quarter n)).pred

def turns (n : Nat) := height n + 1

theorem turns_eq (n : Nat) : turns n = 2^quarter n :=
  Nat.succ_pred_eq_of_pos (Nat.pow_pos (Nat.zero_lt_succ _))

theorem fourth (n : Nat) : (turns n)^4 ≤ 2^n := by
  rw [turns_eq, power_power]
  exact Nat.pow_le_pow_right (Nat.zero_lt_succ _) (bracket n).1

theorem grows_past {P : Nat → Nat} (poly : Poly P) :
    ∃ m, ∀ n, m ≤ n → P n ≤ turns n := by
  obtain ⟨m, all⟩ := eventual ((poly.mul (.constant 2)).power 4)
  refine ⟨m, ?_⟩
  intro n ge
  have upper : 2^n < (turns n*2)^4 := by
    have lt : 2^n < 2^(n+1) :=
      Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_right (Nat.pow_pos (Nat.zero_lt_succ 1)))
        (Nat.mul_two _).symm
    rw [turns_eq]
    have eq : (2^quarter n * 2)^4 = 2^((quarter n+1)*4) := power_power 2 (quarter n+1) 4
    exact Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_le lt
      (Nat.pow_le_pow_right (Nat.zero_lt_succ _) (bracket n).2)) eq.symm
  exact Nat.le_of_not_lt fun bad => Nat.not_le_of_lt upper <|
    Nat.le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right 2 (Nat.le_of_lt bad)) 4) (all n ge)

theorem poly_need {S K : Nat → Nat} (size : Poly S) (times : Poly K) :
    Poly (fun n => need n (S n) (K n)) := by
  have one := Poly.constant 1
  have two := Poly.constant 2
  have d := Poly.variableN.add two
  have b := (d.add (((d.add d).add two).mul size)).add one
  have p := times.add times
  have l := p.mul (p.mul ((b.add b).add one))
  exact (l.add l).mul (Poly.variableN.add one)

theorem ceiling_scales (n : Nat) (pos : 0 < k) (le : s ≤ k*u) :
    Catalogue.ceiling n s ≤ k*Catalogue.ceiling n u := by
  let d := n+2
  let w := d+d+2
  have step : w*s ≤ k*(w*u) :=
    Nat.le_trans (Nat.mul_le_mul_left w le) (Nat.le_of_eq (swap_left _ _ _))
  have bits : d + w*s ≤ k*(d+w*u) :=
    Nat.le_trans (Nat.add_le_add (Nat.le_mul_of_pos_left d pos) step)
      (Nat.le_of_eq (Nat.mul_add _ _ _).symm)
  exact Nat.le_trans (Nat.add_le_add bits (Nat.le_mul_of_pos_left 1 pos))
    (Nat.le_of_eq (Nat.mul_add _ _ _).symm)

theorem amount_scales (n : Nat) (pos : 0 < k) (le : s ≤ k*u) :
    amount n s k ≤ k*k*k*amount n u 1 := by
  let a := Catalogue.ceiling n s
  let b := Catalogue.ceiling n u
  let h := ceiling_scales n pos le
  have small : a+a+1 ≤ k*(b+b+1) :=
    Nat.le_trans (Nat.add_le_add (Nat.add_le_add h h) (Nat.le_mul_of_pos_left 1 pos))
      (Nat.le_of_eq ((add_eq (Nat.mul_add _ _ _).symm rfl).trans (Nat.mul_add _ _ _).symm))
  have step : (k+k)*((k+k)*(k*(b+b+1))) = k*k*k*amount n u 1 := by
    change _ = k*k*k*((1+1)*((1+1)*(b+b+1)))
    have eq : k+k = k*(1+1) := (Nat.mul_two _).symm
    rw [eq]
    conv => lhs; simp only [reassociate, Nat.mul_comm, swap_left]
    conv => rhs; simp only [reassociate, Nat.mul_comm, swap_left]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ small)) (Nat.le_of_eq step)

theorem need_scales (n : Nat) (pos : 0 < k) (le : s ≤ k*u) :
    need n s k ≤ k*k*k*need n u 1 := by
  have low := amount_scales n pos le
  have supp : support n s k ≤ k*k*k*support n u 1 :=
    Nat.le_trans (Nat.add_le_add low low) (Nat.le_of_eq (Nat.mul_add _ _ _).symm)
  exact Nat.le_trans (Nat.mul_le_mul_right _ supp) (Nat.le_of_eq (reassociate _ _ _))

theorem cap_four (h : s ≤ turns n*u) (small : u ≤ turns n)
    (space : need n u 1 ≤ turns n) : Enough n s (turns n) := by
  let k := turns n
  have live : 0 < k := Nat.zero_lt_succ _
  have cap : k*k*k*k ≤ 2^n :=
    have eq : k^4 = k*k*k*k := by
      change 1*k*k*k*k = _
      rw [Nat.one_mul]
    Nat.le_trans (Nat.le_of_eq eq.symm) (fourth n)
  have fit : need n s k ≤ 2^n :=
    Nat.le_trans (need_scales n live h) (Nat.le_trans (Nat.mul_le_mul_left _ space) cap)
  exact ⟨Nat.le_trans h <| Nat.le_trans (Nat.mul_le_mul_left k small) <|
      Nat.le_trans (Nat.le_mul_of_pos_right _ live)
        (Nat.le_trans (Nat.le_mul_of_pos_right _ live) cap),
    Nat.le_of_mul_le_mul_right (Nat.le_trans fit (populated n)) (Nat.zero_lt_succ _)⟩

theorem many {S : Nat → Nat} (h : Poly S) :
    ∃ m, ∀ n, m ≤ n → ∀ s, s ≤ turns n*S n → Enough n s (turns n) := by
  obtain ⟨a, small⟩ := grows_past h
  obtain ⟨b, fit⟩ := grows_past (poly_need h (.constant 1))
  exact ⟨a+b, fun n le _ lim => cap_four lim (small n (Nat.le_trans (Nat.le_add_right _ _) le))
    (fit n (Nat.le_trans (Nat.le_add_left _ _) le))⟩

theorem feasible {S : Nat → Nat} (h : Poly S) :
    ∃ m, ∀ n, m ≤ n → Enough n (S n) (turns n) :=
  (many h).elim fun m all =>
    ⟨m, fun n ge => all n ge _ (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _))⟩

end PNP.Pure.Balance

#print axioms PNP.Pure.Balance.bracket
#print axioms PNP.Pure.Balance.fourth
#print axioms PNP.Pure.Balance.grows_past
#print axioms PNP.Pure.Balance.poly_need
#print axioms PNP.Pure.Balance.ceiling_scales
#print axioms PNP.Pure.Balance.amount_scales
#print axioms PNP.Pure.Balance.need_scales
#print axioms PNP.Pure.Balance.cap_four
#print axioms PNP.Pure.Balance.many
#print axioms PNP.Pure.Balance.feasible
