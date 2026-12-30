import PNP.PureBalanceScale
import PNP.PureEquivalence

/-!
# One fixed increasing family with repeated comparisons

Select the greatest admissible budget, with zero as a default when
none fits. The computation inspects a potentially enormous catalogue.
There is no polynomial verifier assertion in this construction.
-/

namespace PNP.Pure.Balance

open Tape Cycle

variable {s k t n : Nat}

def search (n k : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => if support n (t+1) k ≤ (layer n).length then t+1 else search n k t

theorem maximum (h : support n s k ≤ (layer n).length) (le : s ≤ t) :
    s ≤ search n k t ∧ search n k t ≤ t ∧ support n (search n k t) k ≤ (layer n).length := by
  induction t with
  | zero =>
    have eq := Nat.le_antisymm le (Nat.zero_le _)
    have ok : support n 0 k ≤ (layer n).length := eq ▸ h
    exact ⟨le, Nat.le_refl _, ok⟩
  | succ t ih =>
    by_cases ok : support n (t+1) k ≤ (layer n).length
    · have eq : search n k (t+1) = t+1 := ite_eq_left ok
      rw [eq]
      exact ⟨le, Nat.le_refl _, ok⟩
    · have eq : search n k (t+1) = search n k t := ite_eq_right ok
      rw [eq]
      have lt : s < t+1 := (Nat.lt_or_eq_of_le le).elim id fun same =>
        False.elim (ok (same ▸ h))
      have prev := ih (Nat.le_of_lt_succ lt)
      exact ⟨prev.1, Nat.le_succ_of_le prev.2.1, prev.2.2⟩

def budget (n : Nat) := search n (turns n) (2^n)

def family : Family := fun n => label n (budget n) (turns n)

theorem increasing (n : Nat) : Increasing (family n) := mono_up _

theorem labelled (n : Nat) : Labelled (family n) :=
  ⟨Cone.positive (lhs (pairs n (budget n) (turns n))), fun _ => Iff.rfl⟩

theorem optimal (h : Enough n s (turns n)) :
    s ≤ budget n ∧ Enough n (budget n) (turns n) := maximum h.2 h.1

theorem finite_pair (h : Enough n s (turns n)) : PairAt s (turns n) (family n) :=
  relax_pair (finite (optimal h).2 (Nat.zero_lt_succ _)) (optimal h).1

theorem abundant {S : Nat → Nat} (h : Poly S) :
    ∃ m, ∀ n, m ≤ n → PairAt (S n) (turns n) (family n) :=
  (feasible h).elim fun m all => ⟨m,fun n le => finite_pair (all n le)⟩

theorem long : Long family := by
  refine ⟨0, ?_⟩
  intro exponent start
  obtain ⟨m, all⟩ := abundant (Poly.variableN.power exponent)
  obtain ⟨b, big⟩ := grows_past (Poly.variableN.add (.constant 1))
  let n := m+b+start
  have hm : m ≤ n := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hb : b ≤ n := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  have enough : n < turns n*(0+1) :=
    Nat.lt_of_lt_of_eq (big n hb) (Nat.mul_one _).symm
  exact ⟨n, Nat.le_add_left _ _, long_at (all n hm) enough⟩

theorem escapes : Escapes family := (long_iff increasing labelled).mp long

theorem repeated : Repeated family := (pairs_iff increasing labelled).mpr long

theorem large : ¬Small family := no_polynomial_family increasing long

theorem not_in_p : ¬InP family := fun p => large (p_subset_small p)

end PNP.Pure.Balance

#print axioms PNP.Pure.Balance.maximum
#print axioms PNP.Pure.Balance.increasing
#print axioms PNP.Pure.Balance.labelled
#print axioms PNP.Pure.Balance.finite_pair
#print axioms PNP.Pure.Balance.abundant
#print axioms PNP.Pure.Balance.long
#print axioms PNP.Pure.Balance.escapes
#print axioms PNP.Pure.Balance.repeated
#print axioms PNP.Pure.Balance.large
#print axioms PNP.Pure.Balance.not_in_p
