import PNP.PureExPadDivision
import PNP.PureBalanceGrowth

/-!
# Polynomial time on exponentially padded lengths

For each fixed polynomial P and positive rate denominator s, all
sufficiently large divisors d satisfy

  P(n + 2^(n/d)) ≤ 2^(n/s)

for all sufficiently large n. Both the threshold and the additive
constant in the all-length exponent can be chosen before d.
-/

namespace PNP.Pure.Tape.TraceBound.ExTime

open PNP.Pure.Tape.Pad.ExPad

variable {P : Nat → Nat} {k d e q n m s : Nat}

def loadSize (d n : Nat) := n + 2^(n/d)

theorem poly_mono (poly : Poly P) (le : n ≤ m) : P n ≤ P m := by
  induction poly with
  | constant _ => exact Nat.le_refl _
  | variableN => exact le
  | add _ _ left right => exact Nat.add_le_add left right
  | mul _ _ left right => exact Nat.mul_le_mul left right

theorem size_mono (hd : 0 < d) (le : n ≤ m) : loadSize d n ≤ loadSize d m :=
  Nat.add_le_add le (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) (div_mono hd le))

theorem size_anti (hd : 0 < d) (le : d ≤ e) (n : Nat) : loadSize e n ≤ loadSize d n :=
  have he := Nat.lt_of_lt_of_le hd le
  have quot : n/e ≤ n/d := (div_iff hd).mpr
    (Nat.le_trans (Nat.mul_le_mul_right _ le) (div_bounds he n).1)
  Nat.add_le_add_left (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) quot) n

theorem size_le (hd : 0 < d) (enough : d*(n/d+1) ≤ 2^(n/d)) :
    loadSize d n ≤ 2^(n/d+1) :=
  have first := Nat.le_trans (Nat.le_of_lt (div_bounds hd n).2) enough
  Nat.le_trans (Nat.add_le_add_right first _) (Nat.le_of_eq (Nat.mul_two _).symm)

theorem exponent_room (hs : 0 < s) (hq : 0 < q) (fit : s*(k+k+1)*q ≤ n) :
    (q+1)*k ≤ n/s := by
  have twice : (q+q)*k = q*(k+k) := by
    rw [← Nat.mul_two q,reassociate,Nat.two_mul]
  have first := Nat.le_trans (Nat.mul_le_mul_right k (Nat.add_le_add_left hq q))
    (Nat.le_of_eq twice)
  have second : (q+1)*k ≤ (k+k+1)*q := Nat.le_trans first
    (Nat.le_trans (Nat.mul_le_mul_left q (Nat.le_succ _)) (Nat.le_of_eq (Nat.mul_comm _ _)))
  exact (div_iff hs).mpr (Nat.le_trans (Nat.mul_le_mul_left s second)
    (Nat.le_trans (Nat.le_of_eq (reassociate _ _ _).symm) fit))

theorem late (poly : Poly P) (hs : 0 < s) :
    ∃ d H, 0 < d ∧ ∀ n, H ≤ n → P (loadSize d n) ≤ 2^(n/s) := by
  obtain ⟨k,L,growth⟩ := poly.eventual
  let d := s*(k+k+1)
  have hd : 0 < d := Nat.mul_pos hs (Nat.zero_lt_succ _)
  obtain ⟨A,large⟩ := Balance.eventual
    ((Poly.constant d).mul (Poly.variableN.add (.constant 1)))
  refine ⟨d,L+d*(A+1),hd,?_⟩
  intro n hn
  have big := Nat.le_trans (Nat.le_add_right _ _) hn
  have high : A+1 ≤ n/d := (div_iff hd).mpr (Nat.le_trans (Nat.le_add_left _ _) hn)
  have room := exponent_room hs (Nat.lt_of_lt_of_le (Nat.zero_lt_succ A) high)
    (div_bounds hd n).1
  have first := growth (loadSize d n) (Nat.le_trans big (Nat.le_add_right _ _))
  have padded := size_le hd (large (n/d) (Nat.le_of_succ_le high))
  exact Nat.le_trans first (Nat.le_trans (Nat.pow_le_pow_left padded k)
    (Nat.le_trans (Nat.le_of_eq (Vote.power_power 2 (n/d+1) k))
      (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) room)))

theorem scaled (poly : Poly P) (hs : 0 < s) :
    ∃ D H C, 0 < D ∧ ∀ d, D ≤ d →
      (∀ n, H ≤ n → P (loadSize d n) ≤ 2^(n/s)) ∧
      (∀ n, P (loadSize d n) ≤ 2^(n/s+C)) := by
  obtain ⟨D,H,pos,tail⟩ := late poly hs
  let C := P (loadSize D H)
  refine ⟨D,H,C,pos,?_⟩
  intro d hd
  have le : ∀ n, P (loadSize d n) ≤ P (loadSize D n) :=
    fun n => poly_mono poly (size_anti pos hd n)
  refine ⟨fun n hn => Nat.le_trans (le n) (tail n hn),?_⟩
  intro n
  apply Nat.le_trans (le n)
  rcases Nat.lt_or_ge n H with early | later
  · have short : P (loadSize D n) ≤ C := poly_mono poly (size_mono pos (Nat.le_of_lt early))
    exact Nat.le_trans short (Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
      (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) (Nat.le_add_left C _)))
  · exact Nat.le_trans (tail n later) (Nat.pow_le_pow_right (Nat.zero_lt_succ 1)
      (Nat.le_add_right _ _))

end PNP.Pure.Tape.TraceBound.ExTime

#print axioms PNP.Pure.Tape.TraceBound.ExTime.poly_mono
#print axioms PNP.Pure.Tape.TraceBound.ExTime.size_mono
#print axioms PNP.Pure.Tape.TraceBound.ExTime.size_anti
#print axioms PNP.Pure.Tape.TraceBound.ExTime.size_le
#print axioms PNP.Pure.Tape.TraceBound.ExTime.exponent_room
#print axioms PNP.Pure.Tape.TraceBound.ExTime.late
#print axioms PNP.Pure.Tape.TraceBound.ExTime.scaled
