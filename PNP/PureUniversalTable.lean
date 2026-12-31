import PNP.PureUniversalData

/-!
# Positive tableau checks

Each time slice must contain the facts forced by the preceding slice.
At the last time every marked state must accept. Functionality of the
marks is unnecessary. The first tag of the certificate supplies the
original verifier's n input choices.
-/

namespace PNP.Pure.Tape.Universal

def All (d : Nat) (P : Nat → Prop) := ∀ i, i ≤ d → P i

def Data.guess (z : Data) (i : Nat) := z.cert 0 i 0 0 0 0

def Data.state (z : Data) (t q : Nat) := z.cert 1 t q 0 0 0 = true

def Data.head (z : Data) (t h : Nat) := z.cert 2 t h 0 0 0 = true

def Data.cell (z : Data) (t i a : Nat) := z.cert 3 t i a 0 0 = true

def Data.flag (z : Data) (r q : Nat) := z.program r q 0 0 0 0 = true

def Data.letter (z : Data) (v : Bool) (a : Nat) :=
  (v = false ∧ z.flag 2 a) ∨ (v = true ∧ z.flag 3 a)

def Initial (z : Data) (L R n : Nat) :=
  z.head 0 0 ∧
  All R (fun q => z.flag 0 q → z.state 0 q) ∧
  All R (fun a =>
    All n (fun i => i < n →
      (z.letter (z.input i) a → z.cell 0 i a) ∧
      (z.letter (z.guess i) a → z.cell 0 (n+i) a)) ∧
    (z.flag 1 a → All L (fun i => n+n ≤ i → z.cell 0 i a)))

def Moves (h w j : Nat) :=
  (w = 0 ∧ ((h = 0 ∧ j = 0) ∨ j+1 = h)) ∨
  (w = 1 ∧ j = h) ∨ (w = 2 ∧ h+1 = j)

def Update (z : Data) (L t h u b w : Nat) :=
  z.state (t+1) u ∧ z.cell (t+1) h b ∧
    All L (fun j => Moves h w j → z.head (t+1) j)

def Act (z : Data) (L R t : Nat) :=
  All L fun h => z.head t h →
    All R fun q => z.state t q →
      All R fun a => z.cell t h a →
        All R fun u => All R fun b => All R fun w =>
          z.program 5 q a u b w = true → Update z L t h u b w

def Keep (z : Data) (L R t : Nat) :=
  All L fun h => z.head t h →
    All L fun i => i ≠ h →
      All R fun a => z.cell t i a → z.cell (t+1) i a

def Final (z : Data) (L R : Nat) :=
  All R (fun q => z.state L q → z.flag 4 q)

def Tableau (z : Data) (L R n : Nat) :=
  Initial z L R n ∧
  All L (fun t => t < L → Act z L R t ∧ Keep z L R t) ∧
  Final z L R

def witness (z : Data) (n : Nat) : Word n := fun i => z.guess i.val

theorem guessed (z : Data) {n : Nat} (i : Fin n) :
    witness z n i = z.guess i.val := rfl

end PNP.Pure.Tape.Universal

#print axioms PNP.Pure.Tape.Universal.guessed
