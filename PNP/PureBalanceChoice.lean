import PNP.PureBalanceGap
import PNP.PureWeights

/-!
# A potential on orientations of disjoint pairs

Every test carries both a forward weight and a backward weight.
Appending one more pair in its two possible directions gives exactly
twice the old total times p+1. We use natural-number comparisons.
-/

namespace PNP.Pure.Balance

open Vote Catalogue

abbrev Duo (W : Type) := Input W × Input W

variable {W : Type} {p b : Nat}

def score (p : Nat) (g : Input W → Bool) (x y : Duo W → Input W) :
    List (Duo W) → Nat
  | [] => 1
  | z :: l => score p g x y l * scale p (g (x z)) (g (y z))

theorem scored (p : Nat) (g : Input W → Bool) (x y : Duo W → Input W)
    (l : List (Duo W)) :
    Balanced p l.length (score p g x y l) (hits (l.map x) g) (hits (l.map y) g) := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons z l ih => exact update ih (g (x z)) (g (y z))

def row (p : Nat) (l : List (Duo W)) (g : Input W → Bool) :=
  score p g Prod.fst Prod.snd l + score p g Prod.snd Prod.fst l

def energy (p : Nat) (tests : Signals (Input W)) (l : List (Duo W)) :=
  Vote.mass (row p l) tests

theorem mean (p : Nat) (u v : Bool) : scale p u v + scale p v u = (p+1)+(p+1) := by
  have eq : (p+1)+(p+1) = p+(p+2) := Nat.succ_add _ _
  cases u <;> cases v
  · rfl
  · exact (Nat.add_comm _ _).trans eq.symm
  · exact eq.symm
  · rfl

theorem row_sum (p : Nat) (l : List (Duo W)) (a b : Input W) (g : Input W → Bool) :
    row p ((a,b)::l) g + row p ((b,a)::l) g = row p l g * ((p+1)+(p+1)) := by
  let u := score p g Prod.fst Prod.snd l
  let v := score p g Prod.snd Prod.fst l
  have norm := mean p (g a) (g b)
  have flip := mean p (g b) (g a)
  have dist : u*((p+1)+(p+1)) + v*((p+1)+(p+1)) = (u+v)*((p+1)+(p+1)) :=
    (add_eq (Nat.mul_comm _ _) (Nat.mul_comm _ _)).trans <|
      (Nat.mul_add _ _ _).symm.trans (Nat.mul_comm _ _)
  exact (sum_grid _ _ _ _).trans <|
    (add_eq (Nat.mul_add u _ _).symm (Nat.mul_add v _ _).symm).trans <|
      (add_eq (times rfl norm) (times rfl flip)).trans dist

theorem energy_sum (p : Nat) (tests : Signals (Input W)) (l : List (Duo W))
    (a b : Input W) :
    energy p tests ((a,b)::l) + energy p tests ((b,a)::l) =
      energy p tests l * ((p+1)+(p+1)) := by
  induction tests with
  | nil => exact (Nat.zero_mul _).symm
  | cons g tests ih =>
    have dist := Nat.mul_add ((p+1)+(p+1)) (energy p tests l) (row p l g)
    exact (sum_grid _ _ _ _).trans <| (add_eq ih (row_sum _ _ _ _ _)).trans <|
      (add_eq (Nat.mul_comm _ _) (Nat.mul_comm _ _)).trans <|
        dist.symm.trans (Nat.mul_comm _ _)

theorem lower_half {a c t : Nat} (sum : a+c = t+t) (lo : a ≤ c) : a ≤ t := by
  rcases Nat.lt_or_ge t a with lt | ge
  · exact False.elim (Nat.ne_of_lt (Nat.add_lt_add lt (Nat.lt_of_lt_of_le lt lo)) sum.symm)
  · exact ge

def choose (p : Nat) (tests : Signals (Input W)) (l : List (Duo W)) (x y : Input W) :=
  if energy p tests ((x,y)::l) ≤ energy p tests ((y,x)::l) then
    (x,y)::l else (y,x)::l

theorem choice (p : Nat) (tests : Signals (Input W)) (l : List (Duo W)) (x y : Input W) :
    (choose p tests l x y = (x,y)::l ∨ choose p tests l x y = (y,x)::l) ∧
      energy p tests (choose p tests l x y) ≤ energy p tests l * (p+1) := by
  have sum := (energy_sum p tests l x y).trans (Nat.mul_add _ _ _)
  unfold choose
  by_cases h : energy p tests ((x,y)::l) ≤ energy p tests ((y,x)::l)
  · rw [ite_eq_left h]
    exact ⟨.inl rfl, lower_half sum h⟩
  · rw [ite_eq_right h]
    exact ⟨.inr rfl, lower_half ((Nat.add_comm _ _).trans sum)
      (Nat.le_of_lt (Nat.lt_of_not_ge h))⟩

theorem baseline (p : Nat) (tests : Signals (Input W)) :
    energy p tests [] = tests.length*2 := by
  induction tests with
  | nil => rfl
  | cons _ _ ih => exact (add_eq ih rfl).trans (Nat.succ_mul _ _).symm

def orient (p : Nat) (tests : Signals (Input W)) : Nat → Batch W → List (Duo W)
  | 0, _ => []
  | k+1, l =>
    match l with
    | [] | [_] => []
    | x::y::rest => choose p tests (orient p tests k rest) x y

theorem bound (p : Nat) (tests : Signals (Input W)) {k : Nat} {l : Batch W}
    (room : k+k ≤ l.length) :
    (orient p tests k l).length = k ∧
    energy p tests (orient p tests k l) ≤ tests.length*2 * (p+1)^k := by
  induction k generalizing l with
  | zero =>
    exact ⟨rfl, Nat.le_of_eq ((baseline p tests).trans (Nat.mul_one _).symm)⟩
  | succ k ih =>
    have need : k+k+2 ≤ l.length :=
      Nat.le_trans (Nat.le_of_eq (Nat.succ_add k (k+1)).symm) room
    match l with
    | [] => exact False.elim (Nat.not_lt_zero _ need)
    | [_] => exact False.elim (Nat.not_lt_zero _ (Nat.le_of_succ_le_succ need))
    | x::y::l =>
      have tail := ih (l := l) (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ need))
      have pair := choice p tests (orient p tests k l) x y
      constructor
      · rcases pair.1 with a | a
        · exact (congrArg List.length a).trans (congrArg Nat.succ tail.1)
        · exact (congrArg List.length a).trans (congrArg Nat.succ tail.1)
      · exact Nat.le_trans pair.2 (Nat.le_trans (Nat.mul_le_mul_right _ tail.2)
          (Nat.le_of_eq (reassociate _ _ _)))

abbrev lhs (l : List (Duo W)) := l.map Prod.fst

abbrev rhs (l : List (Duo W)) := l.map Prod.snd

def Close (tests : Signals (Input W)) (A B : Batch W) (e : Nat) :=
  ∀ g ∈ tests, hits A g ≤ hits B g + e

theorem pred_bound {x y : Nat} (hp : 0 < p)
    (lt : x < y+tolerance p b) : x ≤ y+(tolerance p b).pred :=
  Nat.le_of_lt_succ (Nat.lt_of_lt_of_eq lt <|
    congrArg (y+·) (Nat.succ_pred_eq_of_pos (tolerance_pos hp b)).symm)

theorem within_catalogue {tests : Signals (Input W)} {l : Batch W}
    (hp : 0 < p) (size : tests.length*2 ≤ 2^b) (room : length p b + length p b ≤ l.length) :
    let pairs := orient p tests (length p b) l
    Close tests (lhs pairs) (rhs pairs) (tolerance p b).pred ∧
    Close tests (rhs pairs) (lhs pairs) (tolerance p b).pred := by
  let pairs := orient p tests (length p b) l
  have control := bound p tests room
  have estimate : ∀ g ∈ tests, row p pairs g ≤ 2^b * (p+1)^(length p b) :=
    fun _ mem => Nat.le_trans (component (row p pairs) mem)
      (Nat.le_trans control.2 (Nat.mul_le_mul_right _ size))
  have count : pairs.length = length p b := control.1
  constructor
  · intro g mem
    have inv := scored p g Prod.snd Prod.fst pairs
    rw [count] at inv
    exact pred_bound hp (discrepancy hp inv
      (Nat.le_trans (Nat.le_add_left _ _) (estimate g mem)))
  · intro g mem
    have inv := scored p g Prod.fst Prod.snd pairs
    rw [count] at inv
    exact pred_bound hp (discrepancy hp inv
      (Nat.le_trans (Nat.le_add_right _ _) (estimate g mem)))

end PNP.Pure.Balance

#print axioms PNP.Pure.Balance.scored
#print axioms PNP.Pure.Balance.energy_sum
#print axioms PNP.Pure.Balance.choice
#print axioms PNP.Pure.Balance.bound
#print axioms PNP.Pure.Balance.within_catalogue
