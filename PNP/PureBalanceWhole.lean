import PNP.PureBalanceRemainder

/-!
# Accuracy on the whole layer

Even granting all unselected points, a general program of the
specified budget has accuracy strictly between one half minus
1/(2K) and one half plus 1/(2K). Here K = 2^floor(n/4).
-/

namespace PNP.Pure.Balance

open Tape Cycle

variable {W : Type} {n k r : Nat}

theorem uncons {l : Batch W} {x y : Input W}
    (len : (x::y::l).length = k+1+(k+1)+r) : l.length = k+k+r := by
  have eq : k+1+(k+1)+r = k+k+r+2 :=
    (add_eq (Nat.succ_add k (k+1)) rfl).trans (Nat.add_right_comm (k+k) 2 r)
  exact congrArg (fun j => j.pred.pred) (len.trans eq)

theorem charged (g : Input W → Bool) (x y : Input W) {l : Batch W} {L : List (Duo W)}
    (old : hits l g ≤ hits (lhs L) g + hits (rhs L) g + r) :
    hits (x::y::l) g ≤ hits (lhs ((x,y)::L)) g + hits (rhs ((x,y)::L)) g + r := by
  let a := hits (lhs L) g
  let b := hits (rhs L) g
  have eq : a + bit (g x) + (b + bit (g y)) + r = a + b + r + bit (g y) + bit (g x) :=
    (add_eq (Vote.sum_grid _ _ _ _) rfl).trans <|
      (Nat.add_right_comm _ _ _).trans <| (add_eq rfl (Nat.add_comm _ _)).trans
        (Nat.add_assoc _ _ _).symm
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right old _) _)
    (Nat.le_of_eq eq.symm)

theorem outliers {l : Batch W} (p : Nat) (tests : Catalogue.Signals (Input W))
    (g : Input W → Bool) (len : l.length = k+k+r) :
    let L := orient p tests k l
    hits l g ≤ hits (lhs L) g + hits (rhs L) g + r := by
  induction k generalizing l with
  | zero =>
    have le := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (Cone.partition l g))
    exact Nat.le_trans le <| Nat.le_of_eq (len.trans
      ((Nat.zero_add _).trans (Nat.zero_add _).symm))
  | succ k ih =>
    have need : k+1+(k+1) ≤ l.length :=
      Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq len.symm)
    match l with
    | [] => exact False.elim (Nat.not_lt_zero _ need)
    | [_] =>
      have step : (k+1+k)+1 ≤ 1 := need
      have le : k+1 ≤ 0 := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_succ_le_succ step)
      exact False.elim (Nat.not_lt_zero _ le)
    | x::y::rest =>
      let T := orient p tests k rest
      have old := ih (uncons len)
      change hits (x::y::rest) g ≤ hits (lhs (choose p tests T x y)) g +
        hits (rhs (choose p tests T x y)) g + r
      rcases (choice p tests T x y).1 with a | a
      · rw [a]
        exact charged g x y old
      · rw [a]
        have eq : hits (x::y::rest) g = hits (y::x::rest) g :=
          Nat.add_right_comm (hits rest g) _ _
        exact Nat.le_trans (Nat.le_of_eq eq) (charged g y x old)

def target (n : Nat) := Cone.positive (positive n)

theorem target_iff (x : Word n) : family n x ↔ target n x = true := Iff.rfl

def graded (g : Word n → Bool) (x : Word n) :=
  if target n x then g x else !(g x)

def scoreOn (g : Word n → Bool) := hits (layer n) (graded g)

theorem agree_list {l : Batch (Fin n)} {f g : Word n → Bool}
    (h : ∀ x ∈ l, f x = g x) : hits l f = hits l g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    exact add_eq (ih (fun y hy => h y (.tail _ hy))) (congrArg bit (h _ (.head _)))

theorem on_sample (g : Word n → Bool) :
    hits (positive n) (graded g) + hits (negative n) (graded g) =
      correct (positive n) (negative n) g := by
  have sides := labels n (budget n) (turns n)
  have pos : hits (positive n) (graded g) = hits (positive n) g :=
    agree_list (fun x mem => ite_eq_left ((target_iff x).mp (sides.1 x mem)))
  have neg : hits (negative n) (graded g) = Cone.misses (negative n) g :=
    agree_list (fun x mem => ite_eq_right fun h => sides.2 x mem ((target_iff x).mpr h))
  exact add_eq pos neg

theorem total_score (g : Word n → Bool)
    (len : (layer n).length = massAt n + massAt n + r) :
    scoreOn g ≤ correct (positive n) (negative n) g + r :=
  Nat.le_trans (outliers (rate n) (Catalogue.tests n (budget n)) (graded g) len)
    (Nat.le_of_eq (add_eq (on_sample g) rfl))

theorem swapped (g : Word n → Bool) :
    correct (positive n) (negative n) (fun x => !g x) = correct (negative n) (positive n) g :=
  have twice : Cone.misses (negative n) (fun x => !g x) = hits (negative n) g :=
    Vote.hits_eq (fun x => (involution (g x)).symm) _
  (add_eq rfl twice).trans (Nat.add_comm _ _)

theorem half_factor (n : Nat) :
    (rate n + 1)*massAt n + massAt n = (turns n+1)*(massAt n + massAt n) := by
  have eq : (turns n+1)+(turns n+1) = rate n+1+1 := Nat.succ_add (turns n) (turns n+1)
  exact (Nat.succ_mul _ _).symm.trans <| (Vote.times eq.symm rfl).trans <|
    (Nat.mul_comm _ _).trans <| (Nat.mul_add _ _ _).trans <|
      (add_eq (Nat.mul_comm _ _) (Nat.mul_comm _ _)).trans (Nat.mul_add _ _ _).symm

theorem extend_score (g : Word n → Bool) (good : Enough n (rate n+rate n) (turns n))
    (low : rate n * correct (positive n) (negative n) g < (rate n+1)*massAt n) :
    rate n * scoreOn g < (turns n+1)*(layer n).length := by
  obtain ⟨r, len, tail⟩ := leftover good
  calc
    _ ≤ rate n * (correct (positive n) (negative n) g + r) :=
      Nat.mul_le_mul_left _ (total_score g len)
    _ = rate n * correct (positive n) (negative n) g + rate n*r := Nat.mul_add _ _ _
    _ < (rate n + 1)*massAt n + massAt n := Nat.add_lt_add low tail
    _ = (turns n+1)*(massAt n + massAt n) := half_factor n
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq len.symm))

def Fair (g : Word n → Bool) :=
  rate n * scoreOn g < (turns n+1)*(layer n).length ∧
  rate n * scoreOn (fun x => !g x) < (turns n+1)*(layer n).length

theorem extend_both {g : Word n → Bool} (good : Enough n (rate n+rate n) (turns n))
    (near : NearHalf g) : Fair g := by
  refine ⟨extend_score g good near.1, extend_score _ good ?_⟩
  rw [swapped]
  exact near.2

theorem room_eventually : ∃ b, ∀ n, b ≤ n → Enough n (rate n+rate n) (turns n) := by
  obtain ⟨b, room⟩ := many (Poly.constant 4)
  refine ⟨b, fun n ge => room n ge _ ?_⟩
  have eq : rate n+rate n = turns n * 4 :=
    (add_eq (Nat.mul_two _).symm (Nat.mul_two _).symm).trans (Nat.mul_add _ 2 2).symm
  exact Nat.le_of_eq eq

theorem large_cost (n m : Nat) : layerCost n (turns n*m) ≤ turns n * layerCost n m :=
  Nat.le_trans (Nat.add_le_add (Nat.le_of_eq (Vote.swap_left _ _ _))
    (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _))) (Nat.le_of_eq (Nat.mul_add _ _ _).symm)

theorem huge_sample {S : Nat → Nat} (h : Poly S) :
    ∃ m, ∀ n, m ≤ n → ∀ p : Program (Fin n), p.size ≤ turns n * S n → NearHalf (output p) :=
  (many h.layer).elim fun m all =>
    ⟨m, fun n ge => hard_sample (all n ge _ (large_cost n (S n)))⟩

theorem huge_layer {S : Nat → Nat} (h : Poly S) :
    ∃ m, ∀ n, m ≤ n → ∀ p : Program (Fin n), p.size ≤ turns n * S n → Fair (output p) := by
  obtain ⟨a, sample⟩ := huge_sample h
  obtain ⟨b, room⟩ := room_eventually
  exact ⟨a+b, fun n ge p cost =>
    extend_both (room n (Nat.le_trans (Nat.le_add_left _ _) ge))
      (sample n (Nat.le_trans (Nat.le_add_right _ _) ge) p cost)⟩

theorem whole_layer {S : Nat → Nat} (h : Poly S) :
    ∃ m, ∀ n, m ≤ n → ∀ p : Program (Fin n), p.size ≤ S n → Fair (output p) := by
  obtain ⟨a, sample⟩ := accuracy h
  obtain ⟨b, room⟩ := room_eventually
  exact ⟨a+b, fun n ge p cost =>
    extend_both (room n (Nat.le_trans (Nat.le_add_left _ _) ge))
      (sample n (Nat.le_trans (Nat.le_add_right _ _) ge) p cost)⟩

end PNP.Pure.Balance

#print axioms PNP.Pure.Balance.outliers
#print axioms PNP.Pure.Balance.target_iff
#print axioms PNP.Pure.Balance.on_sample
#print axioms PNP.Pure.Balance.total_score
#print axioms PNP.Pure.Balance.extend_score
#print axioms PNP.Pure.Balance.huge_sample
#print axioms PNP.Pure.Balance.huge_layer
#print axioms PNP.Pure.Balance.whole_layer
