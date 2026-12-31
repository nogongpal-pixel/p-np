import PNP.PureLiftProgram

/-!
# Machine runs on a word followed by a block of one symbol

The length of the block may depend on the input length. The machine
sees the same ordinary input cells, followed by m extra cells. This
is notation for the starting configuration of a simulation.
-/

namespace PNP.Pure.Tape.Pad

variable {n : Nat} {Q Γ : Type}

def start (M : Machine Q Γ) (fill : Γ) (x : Word n) (m : Nat) : Config Q Γ :=
  ⟨M.start,0,fun i => if h : i < n then M.code (x ⟨i,h⟩) else
    if i < n+m then fill else M.blank⟩

def march (M : Machine Q Γ) (c : Config Q Γ) : Nat → Config Q Γ
  | 0 => c
  | t+1 => M.step (march M c t)

def Works (M : Machine Q Γ) (fill : Γ) (p t : Nat → Nat) (F : Family) :=
  ∀ n (x : Word n),
    M.halted (march M (start M fill x (p n)) (t n)).state = true ∧
    (F n x ↔ M.accept (march M (start M fill x (p n)) (t n)).state = true)

theorem start_base (M : Machine Q Γ) (fill : Γ) (x : Word n) (i : Nat) :
    (start M fill x 0).cells i = (M.load x).cells i := by
  unfold start Machine.load
  dsimp only
  by_cases h : i < n
  · rw [dite_eq_left h,dite_eq_left h]
  · rw [dite_eq_right h,dite_eq_right h]
    exact ite_eq_right h

end PNP.Pure.Tape.Pad

#print axioms PNP.Pure.Tape.Pad.start_base
