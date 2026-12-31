import PNP.PureTableauProgram

/-!
# Reading the initial word and writing a single cell

The source occupies [0,n), the guess occupies [n,n+n), and every cell
from n+n onward is blank. Both soundness and completeness use the same
characterizations of the three regions.
-/

namespace PNP.Pure.Tape.Universal.TableauProof

open PNP.Pure.Tape.Index

variable {Q Γ : Type} {L R n i a : Nat} {z : Data} {x y : Word n}

def GuessAt (z : Data) (y : Word n) := ∀ i, i < n → z.guess i = Lift.stream y i

theorem witness_guess (z : Data) (n : Nat) : GuessAt z (witness z n) :=
  fun _ hi => (Lift.in_word (witness z n) hi).symm

variable (M : Machine Q Γ)

theorem input_cell (p : ProgramAt z R (describe M)) (src : SourceAt z x)
    (y : Word n) (hi : i < n) (ha : a ≤ R) :
    z.letter (z.input i) a ↔ a = symbolIndex M ((M.load (append x y)).cells i) := by
  have load : (M.load (append x y)).cells i =
      M.code (append x y ⟨i,Nat.lt_add_right n hi⟩) :=
    dite_eq_left (Nat.lt_add_right n hi)
  rw [src i hi, Lift.in_word x hi, load, append_left x y ⟨i,hi⟩]
  exact letter M p ha _

theorem guess_cell (p : ProgramAt z R (describe M)) (x : Word n)
    (guess : GuessAt z y) (hi : i < n) (ha : a ≤ R) :
    z.letter (z.guess i) a ↔ a = symbolIndex M ((M.load (append x y)).cells (n+i)) := by
  have load : (M.load (append x y)).cells (n+i) =
      M.code (append x y ⟨n+i,Nat.add_lt_add_left hi n⟩) :=
    dite_eq_left (Nat.add_lt_add_left hi n)
  rw [guess i hi, Lift.in_word y hi, load, append_right x y i hi]
  exact letter M p ha _

theorem blank_cell (p : ProgramAt z R (describe M)) (x y : Word n)
    (hi : n+n ≤ i) (ha : a ≤ R) :
    z.flag 1 a ↔ a = symbolIndex M ((M.load (append x y)).cells i) := by
  have load : (M.load (append x y)).cells i = M.blank :=
    dite_eq_right (Nat.not_lt_of_ge hi)
  rw [load]
  exact blank M p ha

theorem changed (c : Config Q Γ) :
    (M.step c).cells c.head = (M.rule c.state (c.cells c.head)).write :=
  ite_eq_left rfl

theorem untouched (c : Config Q Γ) (hi : i ≠ c.head) :
    (M.step c).cells i = c.cells i :=
  ite_eq_right hi

end PNP.Pure.Tape.Universal.TableauProof

#print axioms PNP.Pure.Tape.Universal.TableauProof.witness_guess
#print axioms PNP.Pure.Tape.Universal.TableauProof.input_cell
#print axioms PNP.Pure.Tape.Universal.TableauProof.guess_cell
#print axioms PNP.Pure.Tape.Universal.TableauProof.blank_cell
#print axioms PNP.Pure.Tape.Universal.TableauProof.changed
#print axioms PNP.Pure.Tape.Universal.TableauProof.untouched
