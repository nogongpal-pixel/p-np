import PNP.PureLayerChoice

/-!
# Finding a populated Hamming layer without a choice principle

Keep a running index of a largest layer so far, retaining the previous
index on ties. All words at width n occur within the first n+1 layers.
-/

namespace PNP.Pure.Balance

open Tape Cycle

variable {n r i : Nat}

def bucket (l : Batch (Fin n)) (i : Nat) :=
  pick (fun x => decide (wt x = i)) l

theorem member {x : Word n} {l : Batch (Fin n)} (mem : x ∈ bucket l i) :
    x ∈ l ∧ wt x = i :=
  ⟨(picked mem).1, (truth _).mp (picked mem).2⟩

theorem miss {x : Word n} (l : Batch (Fin n)) (ne : wt x ≠ i) :
    bucket (x::l) i = bucket l i :=
  ite_eq_right fun h => ne ((truth _).mp h)

theorem hit {x : Word n} (l : Batch (Fin n)) (eq : wt x = i) :
    bucket (x::l) i = x :: bucket l i :=
  ite_eq_left ((truth _).mpr eq)

def through (l : Batch (Fin n)) : Nat → Nat
  | 0 => 0
  | r+1 => through l r + (bucket l r).length

theorem no_change (x : Word n) (l : Batch (Fin n)) (h : r ≤ wt x) :
    through (x::l) r = through l r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have eq := miss l (Nat.ne_of_gt h)
    exact add_eq (ih (Nat.le_of_succ_le h)) (congrArg List.length eq)

theorem gained (x : Word n) (l : Batch (Fin n)) (h : wt x < r) :
    through (x::l) r = through l r + 1 := by
  induction r with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ r ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with lt | eq
    · exact (add_eq (ih lt) (congrArg List.length (miss l (Nat.ne_of_lt lt)))).trans
        (Nat.succ_add _ _)
    · have inc := add_eq (no_change x l (Nat.le_of_eq eq.symm)) (congrArg List.length (hit l eq))
      exact inc

theorem no_words (n r : Nat) : through (n := n) [] r = 0 := by
  induction r with
  | zero => rfl
  | succ _ ih => exact ih

theorem total (l : Batch (Fin n)) : through l (n+1) = l.length := by
  induction l with
  | nil => exact no_words _ _
  | cons x l ih =>
    have le : wt x ≤ n := Nat.le_trans (count_cap x (positions n))
      (Nat.le_of_eq (positions_length n))
    exact (gained x l (Nat.lt_succ_of_le le)).trans (congrArg Nat.succ ih)

def best (l : Batch (Fin n)) : Nat → Nat
  | 0 => 0
  | i+1 =>
    let prev := best l i
    if (bucket l prev).length < (bucket l (i+1)).length then i+1 else prev

theorem largest (l : Batch (Fin n)) (le : i ≤ r) :
    (bucket l i).length ≤ (bucket l (best l r)).length := by
  induction r generalizing i with
  | zero =>
    have eq : i = 0 := Nat.le_antisymm le (Nat.zero_le _)
    exact Nat.le_of_eq (congrArg (fun t => (bucket l t).length) eq)
  | succ r ih =>
    by_cases big : (bucket l (best l r)).length < (bucket l (r+1)).length
    · have eq : best l (r+1) = r+1 := ite_eq_left big
      rw [eq]
      rcases Nat.lt_or_eq_of_le le with lt | same
      · exact Nat.le_trans (ih (Nat.le_of_lt_succ lt)) (Nat.le_of_lt big)
      · exact Nat.le_of_eq (congrArg (fun t => (bucket l t).length) same)
    · have eq : best l (r+1) = best l r := ite_eq_right big
      rw [eq]
      rcases Nat.lt_or_eq_of_le le with lt | same
      · exact ih (Nat.le_of_lt_succ lt)
      · exact Nat.le_trans (Nat.le_of_eq (congrArg (fun t => (bucket l t).length) same))
          (Nat.le_of_not_lt big)

theorem pigeonhole (l : Batch (Fin n)) (le : r ≤ n+1) :
    through l r ≤ (bucket l (best l n)).length * r := by
  induction r with
  | zero => exact Nat.le_refl _
  | succ r ih =>
    exact Nat.add_le_add (ih (Nat.le_of_succ_le le)) (largest l (Nat.le_of_succ_le_succ le))

def top (n : Nat) := best (words n) n

def layer (n : Nat) := bucket (words n) (top n)

theorem populated (n : Nat) : 2^n ≤ (layer n).length * (n+1) :=
  Nat.le_trans (Nat.le_of_eq ((total (words n)).trans (word_count n)).symm)
    (pigeonhole _ (Nat.le_refl _))

theorem at_top (n : Nat) : On (top n) (layer n) := fun _ hx => (member hx).2

end PNP.Pure.Balance

#print axioms PNP.Pure.Balance.total
#print axioms PNP.Pure.Balance.largest
#print axioms PNP.Pure.Balance.pigeonhole
#print axioms PNP.Pure.Balance.populated
#print axioms PNP.Pure.Balance.at_top
