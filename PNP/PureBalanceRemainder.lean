import PNP.PureBalancePrediction

/-!
# How much of the largest layer is sampled?

The number of selected points is affine in the test budget. Maximality
leaves fewer than one increment unused, even when the catalogue upper
limit is reached. This gives a bound for the entire layer.
-/

namespace PNP.Pure.Balance

open Tape Cycle

variable {n s : Nat}

def width (n : Nat) := (n+2)+(n+2)+2

def increment (n : Nat) := rate n * (rate n * (width n + width n))

theorem next_ceiling (n s : Nat) :
    Catalogue.ceiling n (s+1) = Catalogue.ceiling n s + width n :=
  have eq : Catalogue.bits (n+2) (s+1) = Catalogue.bits (n+2) s + width n :=
    (Nat.add_assoc _ _ _).symm
  (congrArg Nat.succ eq).trans (Nat.add_right_comm (Catalogue.bits (n+2) s) (width n) 1)

theorem next_mass (n s : Nat) :
    amount n (s+1) (turns n) = amount n s (turns n) + increment n := by
  let b := Catalogue.ceiling n s
  let c := Catalogue.ceiling n (s+1)
  have eq : c+c+1 = b+b+1+(width n + width n) :=
    (add_eq ((add_eq (next_ceiling n s) (next_ceiling n s)).trans
      (Vote.sum_grid _ _ _ _)) rfl).trans (Nat.add_right_comm _ _ _)
  exact (congrArg (fun t => rate n * (rate n * t)) eq).trans <|
    (congrArg (rate n * ·) (Nat.mul_add _ _ _)).trans (Nat.mul_add _ _ _)

theorem grows (n s : Nat) : increment n * s ≤ amount n s (turns n) := by
  induction s with
  | zero => exact Nat.zero_le _
  | succ s ih =>
    exact Nat.le_trans (Nat.add_le_add_right ih _) (Nat.le_of_eq (next_mass _ _).symm)

theorem increment_pos (n : Nat) : 0 < increment n :=
  Nat.mul_pos (Nat.zero_lt_succ _)
    (Nat.mul_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))

theorem below_limit (h : support n s (turns n) ≤ (layer n).length) : s ≤ 2^n :=
  have size : (layer n).length ≤ 2^n :=
    Nat.le_trans (compact _ _) (Nat.le_of_eq (word_count _))
  Nat.le_trans (Nat.le_mul_of_pos_left s (increment_pos n)) <|
    Nat.le_trans (grows n s) <| Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans h size)

theorem maximal (n : Nat) : (layer n).length < support n (budget n+1) (turns n) :=
  Nat.lt_of_not_ge fun h =>
    Nat.not_le_of_lt (Nat.lt_succ_self _) (optimal ⟨below_limit h,h⟩).1

theorem leftover (good : Enough n (rate n+rate n) (turns n)) :
    ∃ r, (layer n).length = massAt n + massAt n + r ∧ rate n*r < massAt n := by
  obtain ⟨le, h⟩ := optimal good
  obtain ⟨r,eq⟩ := difference h.2
  refine ⟨r, eq, ?_⟩
  have cut : r < increment n + increment n := by
    have size : support n (budget n + 1) (turns n) =
        support n (budget n) (turns n) + (increment n + increment n) :=
      (add_eq (next_mass _ _) (next_mass _ _)).trans (Vote.sum_grid _ _ _ _)
    exact Nat.lt_of_add_lt_add_left (Nat.lt_of_le_of_lt (Nat.le_of_eq eq.symm)
      (Nat.lt_of_lt_of_eq (maximal n) size))
  calc
    _ < rate n * (increment n + increment n) := Nat.mul_lt_mul_of_pos_left cut (Nat.zero_lt_succ _)
    _ = increment n * (rate n + rate n) :=
      (Nat.mul_add _ _ _).trans <| (add_eq (Nat.mul_comm _ _) (Nat.mul_comm _ _)).trans
        (Nat.mul_add _ _ _).symm
    _ ≤ increment n * budget n := Nat.mul_le_mul_left _ le
    _ ≤ _ := grows n _

end PNP.Pure.Balance

#print axioms PNP.Pure.Balance.next_mass
#print axioms PNP.Pure.Balance.grows
#print axioms PNP.Pure.Balance.maximal
#print axioms PNP.Pure.Balance.leftover
