import PNP.PureFamily

/-!
# Indices for reading paired triples from opposite ends

At iteration i there are h complete pairs left and d extra cells.
The right boundary is exclusive and the input length stays fixed.
-/

namespace PNP.Pure.Tape.Lift

def minus : Nat → Nat → Nat
  | a, 0 => a
  | 0, _+1 => 0
  | a+1, b+1 => minus a b

theorem minus_right (a b : Nat) : minus (a+b) b = a := by
  induction b with
  | zero => cases a <;> rfl
  | succ _ ih => exact ih

theorem minus_left (a b : Nat) : minus (a+b) a = b :=
  (congrArg (fun n => minus n a) (Nat.add_comm a b)).trans (minus_right b a)

def edge (i h d : Nat) := 3*i + 6*h + d

theorem twice_three (k : Nat) : 3*k+3*k = 6*k :=
  (add_eq (Nat.mul_comm _ _) (Nat.mul_comm _ _)).trans <|
    (Nat.mul_add k 3 3).symm.trans (Nat.mul_comm _ _)

theorem edge_next (i h d : Nat) : edge i (h+1) d = edge (i+1) h d + 3 :=
  have aux : 3*i + 6*(h+1) = 3*(i+1) + 6*h + 3 :=
    (Nat.add_assoc (3*i) (6*h) 6).symm.trans
      (congrArg (fun v => v+3) (Nat.add_right_comm (3*i) 3 (6*h)).symm)
  (add_eq aux rfl).trans (Nat.add_right_comm _ _ _)

theorem edge_lower (i h d : Nat) : 3*i ≤ edge i h d :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)

theorem edge_sum (i h d : Nat) : 3*i + edge i h d = 6*(i+h)+d :=
  (Nat.add_assoc _ _ _).symm.trans <|
    add_eq ((Nat.add_assoc _ _ _).symm.trans <|
      (add_eq (twice_three i) rfl).trans (Nat.mul_add 6 i h).symm) rfl

theorem right_position {i h d N : Nat} (len : N = 6*(i+h)+d) :
    minus N (3*i) = edge i h d :=
  (congrArg (fun v => minus v (3*i)) (len.trans (edge_sum i h d).symm)).trans
    (minus_left _ _)

theorem edge_upper {i h d N : Nat} (len : N = 6*(i+h)+d) : edge i h d ≤ N :=
  Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq ((edge_sum i h d).trans len.symm))

theorem chunks (r N : Nat) : ∃ k d, d < r+1 ∧ N = (r+1)*k+d := by
  induction N with
  | zero => exact ⟨0, 0, Nat.zero_lt_succ _, rfl⟩
  | succ N ih =>
    obtain ⟨k,d,lt,eq⟩ := ih
    rcases Nat.lt_or_eq_of_le lt with less | full
    · exact ⟨k, d+1, less, congrArg Nat.succ eq⟩
    · exact ⟨k+1, 0, Nat.zero_lt_succ _, (congrArg Nat.succ eq).trans
        (congrArg (fun v => (r+1)*k + v) full)⟩

end PNP.Pure.Tape.Lift

#print axioms PNP.Pure.Tape.Lift.edge_next
#print axioms PNP.Pure.Tape.Lift.right_position
#print axioms PNP.Pure.Tape.Lift.chunks
