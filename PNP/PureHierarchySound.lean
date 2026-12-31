import PNP.PureHierarchyData

/-!
# Soundness for a machine reading the original word
-/

namespace PNP.Pure.Tape.DiagonalTime

open Universal Universal.TableauProof PNP.Pure.Tape.Index

variable {Q Γ : Type} (M : Machine Q Γ)
variable {L R n t i q a h : Nat} {x : Word n} {z : Data}

theorem loaded (p : ProgramAt z R (describe M)) (src : SourceAt z x)
    (hi : i < n) (ha : a ≤ R) :
    z.letter (z.input i) a ↔ a = symbolIndex M ((M.load x).cells i) := by
  have load : (M.load x).cells i = M.code (x ⟨i,hi⟩) := dite_eq_left hi
  rw [src i hi,Lift.in_word x hi,load]
  exact letter M p ha _

theorem background (p : ProgramAt z R (describe M)) (x : Word n)
    (hi : n ≤ i) (ha : a ≤ R) :
    z.flag 1 a ↔ a = symbolIndex M ((M.load x).cells i) := by
  have load : (M.load x).cells i = M.blank := dite_eq_right (Nat.not_lt_of_ge hi)
  rw [load]
  exact blank M p ha

theorem at_start (size : TableauProof.Fits M L R n) (p : ProgramAt z R (describe M))
    (src : SourceAt z x) (init : Begin z L R n) : Marked M z L 0 (M.load x) := by
  have first := state_le M size.2.2.2.1 M.start
  refine ⟨init.2.1 _ first ((start M p first).mpr rfl),init.1,?_⟩
  intro j hL
  have ha := symbol_le M size.2.2.2.2 ((M.load x).cells j)
  have entry := init.2.2 _ ha
  rcases Nat.lt_or_ge j n with lo | hi
  · exact entry.1 j lo ((loaded M p src lo ha).mpr rfl)
  · exact entry.2 ((background M p x hi ha).mpr rfl) j hL hi

theorem all_times (size : TableauProof.Fits M L R n) (p : ProgramAt z R (describe M))
    (src : SourceAt z x) (table : Run z L R n) :
    ∀ t, t ≤ L → Marked M z L t (M.after x t)
  | 0, _ => at_start M size p src table.1
  | t+1, le =>
    have prev := Nat.le_of_succ_le le
    have rules := table.2.1 t prev le
    have here := Nat.le_trans (M.drift x t) prev
    have there := Nat.le_trans (M.drift x (t+1)) le
    marked_step M size p _ here there
      (all_times size p src table t prev) rules.1 rules.2

theorem sound (size : TableauProof.Fits M L R n) (p : ProgramAt z R (describe M))
    (src : SourceAt z x) (table : Run z L R n) :
    M.result x L = true :=
  have marked := all_times M size p src table L (Nat.le_refl _)
  have bound := state_le M size.2.2.2.1 (M.after x L).state
  (answer M p bound).mp (table.2.2 _ bound marked.1)

end PNP.Pure.Tape.DiagonalTime

#print axioms PNP.Pure.Tape.DiagonalTime.loaded
#print axioms PNP.Pure.Tape.DiagonalTime.background
#print axioms PNP.Pure.Tape.DiagonalTime.at_start
#print axioms PNP.Pure.Tape.DiagonalTime.all_times
#print axioms PNP.Pure.Tape.DiagonalTime.sound
