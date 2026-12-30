import PNP.PureCatalogue
import PNP.PureProduct

/-!
# An elementary upper bound on the size of the monotone catalogue

The list contains repetitions. Bounding the length controls every
allowed test because the catalogue is complete for the stated budget.
-/

namespace PNP.Pure.Catalogue

open Tape Vote

variable {d k n t : Nat} {X Y : Type}

theorem collect_bound (l : List X) (g : X → List Y)
    (each : ∀ x ∈ l, (g x).length ≤ t) : (collect g l).length ≤ t*l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    exact Nat.le_trans (Nat.le_of_eq ((append_size _ _).trans (Nat.add_comm _ _))) <|
      Nat.add_le_add (ih fun v mem => each v (.tail _ mem)) (each x (.head _))

theorem next_bound (l : Signals X) (limit : l.length ≤ 2^d) :
    (next l).length ≤ 2^(d+d+1) := by
  have each : ∀ x ∈ l, (collect (pair x) l).length ≤ 2*l.length :=
    fun x _ => collect_bound _ _ (fun _ _ => Nat.le_refl _)
  have size : l.length*l.length ≤ 2^(d+d) :=
    Nat.le_trans (Nat.mul_le_mul limit limit) (Nat.le_of_eq (powers _ _ _))
  exact Nat.le_trans (collect_bound _ _ each) <|
    Nat.le_trans (Nat.le_of_eq ((reassociate _ _ _).trans (Nat.mul_comm _ _))) <|
      Nat.mul_le_mul_right _ size

def bits (d k : Nat) := d + (d+d+2)*k

theorem local_bound (l : Signals X) (limit : l.length + k ≤ 2^d) :
    (gates k l).length ≤ 2^(bits d k) := by
  induction k generalizing l with
  | zero => exact limit
  | succ k ih =>
    have le := Nat.le_trans (Nat.le_add_right _ _) limit
    have room : l.length ≤ 2^(bits d k) :=
      Nat.le_trans le <| Nat.pow_le_pow_right (Nat.zero_lt_succ 1) (Nat.le_add_right _ _)
    have rest : ∀ f ∈ next l, (gates k (f::l)).length ≤ 2^(bits d k) :=
      fun f _ => ih (f::l) (Nat.le_trans (Nat.le_of_eq (Nat.succ_add _ _)) limit)
    have count : (next l).length+1 ≤ 2^(d+d+2) :=
      Nat.le_trans (Nat.add_le_add (next_bound l le) (Nat.pow_pos (Nat.zero_lt_succ 1)))
        (Nat.le_of_eq (Nat.mul_two _).symm)
    have size : bits d (k+1) = bits d k + (d+d+2) := (Nat.add_assoc _ _ _).symm
    calc
      _ = l.length + (collect (fun f => gates k (f::l)) (next l)).length := append_size _ _
      _ ≤ 2^(bits d k) + 2^(bits d k)*(next l).length :=
        Nat.add_le_add room (collect_bound _ _ rest)
      _ = 2^(bits d k)*((next l).length+1) := Nat.add_comm _ _
      _ ≤ 2^(bits d k)*2^(d+d+2) := Nat.mul_le_mul_left _ count
      _ = 2^(bits d (k+1)) := (powers _ _ _).trans (congrArg (2^·) size.symm)

theorem high_enough (n : Nat) : n+1 ≤ 2^n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact Nat.le_trans (Nat.add_le_add ih (Nat.pow_pos (Nat.zero_lt_succ 1)))
      (Nat.le_of_eq (Nat.mul_two _).symm)

theorem room_for_pins (h : k ≤ 2^n) : (initial n).length + k ≤ 2^(n+2) := by
  have len : (initial n).length = n+2 :=
    congrArg (·+2) ((mapped_length _ _).trans (positions_length n))
  have pins : (initial n).length ≤ 2^(n+1) :=
    Nat.le_trans (Nat.le_of_eq len) (high_enough (n+1))
  have bound : k ≤ 2^(n+1) :=
    Nat.le_trans h (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) (Nat.le_succ n))
  exact Nat.le_trans (Nat.add_le_add pins bound) (Nat.le_of_eq (Nat.mul_two _).symm)

def ceiling (n k : Nat) := bits (n+2) k + 1

theorem count_tests (h : k ≤ 2^n) : (tests n k).length*2 ≤ 2^(ceiling n k) :=
  Nat.mul_le_mul_right 2 (local_bound (initial n) (room_for_pins h))

end PNP.Pure.Catalogue

#print axioms PNP.Pure.Catalogue.collect_bound
#print axioms PNP.Pure.Catalogue.next_bound
#print axioms PNP.Pure.Catalogue.local_bound
#print axioms PNP.Pure.Catalogue.count_tests
