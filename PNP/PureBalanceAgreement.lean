import PNP.PureBalanceWhole

/-!
# A direct sufficient condition using agreement on the entire layer

The threshold is stated in integers so its strictness also applies to
small denominators. No premise giving a polynomial verifier is proved.
-/

namespace PNP.Pure.Balance

open Tape Cycle

variable {n : Nat} {g : Word n → Bool}

theorem full_partition (g : Word n → Bool) :
    scoreOn g + scoreOn (fun x => !g x) = (layer n).length := by
  have eq : ∀ x, graded (fun x => !g x) x = !(graded g x) := by
    intro x
    unfold graded
    cases target n x <;> rfl
  exact (add_eq rfl (Vote.hits_eq eq _)).trans (Cone.partition _ _)

theorem two_sided (h : Fair g) :
    height n*(layer n).length < rate n*scoreOn g ∧
    rate n*scoreOn g < (turns n+1)*(layer n).length := by
  refine ⟨?_,h.1⟩
  have sum : height n+(turns n+1) = rate n := (Nat.succ_add (height n) (turns n)).symm
  have eq : height n*(layer n).length + (turns n+1)*(layer n).length =
      rate n * scoreOn g + rate n * scoreOn (fun x => !g x) :=
    (add_eq (Nat.mul_comm _ _) (Nat.mul_comm _ _)).trans <|
      (Nat.mul_add _ _ _).symm.trans <| (Nat.mul_comm _ _).trans <|
        (Vote.times sum (full_partition g).symm).trans (Nat.mul_add _ _ _)
  exact Nat.lt_of_add_lt_add_right <| Nat.lt_of_le_of_lt (Nat.le_of_eq eq)
    (Nat.add_lt_add_left h.2 _)

theorem average_case {S : Nat → Nat} (size : Poly S) :
    ∃ m, ∀ n, m ≤ n → ∀ p : Program (Fin n), p.size ≤ S n →
      height n*(layer n).length < rate n*scoreOn (output p) ∧
      rate n*scoreOn (output p) < (turns n+1)*(layer n).length :=
  (whole_layer size).elim fun m hard => ⟨m, fun n ge p cost => two_sided (hard n ge p cost)⟩

theorem exponential {S : Nat → Nat} (size : Poly S) :
    ∃ m, ∀ n, m ≤ n → ∀ p : Program (Fin n), p.size ≤ turns n * S n →
      height n*(layer n).length < rate n*scoreOn (output p) ∧
      rate n*scoreOn (output p) < (turns n+1)*(layer n).length :=
  (huge_layer size).elim fun m hard => ⟨m, fun n ge p cost => two_sided (hard n ge p cost)⟩

def Predicts (F : Family) :=
  ∀ m, ∃ n, m ≤ n ∧ ∃ g : Word n → Bool, (∀ x, F n x ↔ g x = true) ∧
    (turns n+1)*(layer n).length ≤ rate n*scoreOn g

theorem predictor_hard {F : Family} (predicts : Predicts F) : Escapes F := by
  intro S size start
  obtain ⟨m, all⟩ := average_case size
  obtain ⟨n, ge, g, lab, good⟩ := predicts (m+start)
  refine ⟨n, Nat.le_trans (Nat.le_add_left _ _) ge, ?_⟩
  intro p cost sol
  have eq : ∀ x, graded g x = graded (output p) x := by
    intro x
    have bit : g x = output p x := bool_agree ((lab x).symm.trans (sol x))
    unfold graded
    rw [bit]
  have same : scoreOn g = scoreOn (output p) := Vote.hits_eq eq _
  rw [same] at good
  exact Nat.not_le_of_lt (all _ (Nat.le_trans (Nat.le_add_right _ _) ge) p cost).2 good

theorem predicts_self : Predicts family := by
  intro m
  refine ⟨m+1, Nat.le_succ _, target _, fun _ => Iff.rfl, ?_⟩
  have all : ∀ x : Word (m+1), graded (target (m+1)) x = true := by
    intro x
    unfold graded
    cases target (m+1) x <;> rfl
  have eq : scoreOn (target (m+1)) = (layer (m+1)).length := Cone.full _ fun x _ => all x
  rw [eq]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.zero_lt_succ (height (m+1))) (turns (m+1)))

theorem predictor_suffices {F : Family} (check : InNP F) (predicts : Predicts F) :
    ¬PeqNP := by
  intro eq
  obtain ⟨S, size, all⟩ := p_subset_small ((eq F).mpr check)
  obtain ⟨n, _, hard⟩ := predictor_hard predicts S size 0
  obtain ⟨p, cost, sol⟩ := all n
  exact hard p cost sol

end PNP.Pure.Balance

#print axioms PNP.Pure.Balance.full_partition
#print axioms PNP.Pure.Balance.two_sided
#print axioms PNP.Pure.Balance.average_case
#print axioms PNP.Pure.Balance.exponential
#print axioms PNP.Pure.Balance.predictor_hard
#print axioms PNP.Pure.Balance.predicts_self
#print axioms PNP.Pure.Balance.predictor_suffices
