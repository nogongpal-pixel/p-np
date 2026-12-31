import PNP.PureHierarchyWindow
import PNP.PureConstant

/-!
# A dichotomy for the project's natural polynomials

Constant means pointwise constant. No equality of functions is needed.
-/

namespace PNP.Pure.Tape.Width

open Universal Window Roster

variable {F V : Family} {q p : Nat → Nat} {r s : Frame} {e d b c : Nat}

def Flat (q : Nat → Nat) := ∃ c, ∀ n, q n = c

def Large (q : Nat → Nat) := ∀ n, n ≤ q n

theorem separate (small : Flat q) (large : Large q) : False := by
  obtain ⟨c,eq⟩ := small
  exact Nat.not_succ_le_self c (Nat.le_trans (large _) (Nat.le_of_eq (eq _)))

theorem positive (h : Large q) (k : Nat) : 0 < q (k+1) :=
  Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) (h _)

theorem multiply (fixed : ∀ n, p n = c) (lo : Large q) :
    Flat (fun n => p n * q n) ∨ Large (fun n => p n * q n) := by
  cases c with
  | zero => exact .inl ⟨0,fun n => (congrArg (· * q n) (fixed n)).trans (Nat.zero_mul _)⟩
  | succ c =>
    right
    intro n
    have one : 1 ≤ p n := Nat.le_trans (Nat.zero_lt_succ _) (Nat.le_of_eq (fixed n).symm)
    exact Nat.le_trans (lo n) <| Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
      (Nat.mul_le_mul_right _ one)

theorem profile (poly : Poly q) : Flat q ∨ Large q := by
  induction poly with
  | constant c => exact .inl ⟨c,fun _ => rfl⟩
  | variableN => exact .inr fun _ => Nat.le_refl _
  | @add p q _ _ hp hq =>
    rcases hp with ⟨a,left⟩ | lo
    · rcases hq with ⟨b,right⟩ | hi
      · exact .inl ⟨a+b,fun n => add_eq (left n) (right n)⟩
      · exact .inr fun n => Nat.le_trans (hi n) (Nat.le_add_left _ _)
    · exact .inr fun n => Nat.le_trans (lo n) (Nat.le_add_right _ _)
  | @mul p q _ _ hp hq =>
    rcases hp with ⟨a,left⟩ | lo
    · rcases hq with ⟨b,right⟩ | hi
      · exact .inl ⟨a*b,fun n => (congrArg (· * q n) (left n)).trans (congrArg (a * ·) (right n))⟩
      · exact multiply left hi
    · rcases hq with ⟨b,right⟩ | hi
      · rcases multiply right lo with ⟨a,h⟩ | all
        · exact .inl ⟨a,fun n => (Nat.mul_comm _ _).trans (h n)⟩
        · exact .inr fun n => Nat.le_trans (all n) (Nat.le_of_eq (Nat.mul_comm _ _))
      · right
        intro n
        cases n with
        | zero => exact Nat.zero_le _
        | succ n =>
          exact Nat.le_trans (lo _) <| Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
            (Nat.mul_le_mul_left _ (positive hi n))

theorem width_transfer (same : ∀ n, q n = p n) (h : AtWidth F q) : AtWidth F p := by
  obtain ⟨V,fast,ok⟩ := h
  refine ⟨V,fast,fun n x => ?_⟩
  rw [← same n]
  exact ok n x

theorem flat_width (small : Flat q) : AtWidth F q ↔ InP F := by
  obtain ⟨b,h⟩ := small
  exact ⟨fun ok => (Constant.at_constant b).mp (width_transfer h ok),
    fun fast => width_transfer (fun n => (h n).symm) ((Constant.at_constant b).mpr fast)⟩

end PNP.Pure.Tape.Width

#print axioms PNP.Pure.Tape.Width.separate
#print axioms PNP.Pure.Tape.Width.positive
#print axioms PNP.Pure.Tape.Width.multiply
#print axioms PNP.Pure.Tape.Width.profile
#print axioms PNP.Pure.Tape.Width.width_transfer
#print axioms PNP.Pure.Tape.Width.flat_width
