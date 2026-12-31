import PNP.PureHeader

/-!
# Access ports for a bounded computation tableau

The length n of the original word, the header parameter R, and
the length L of the padded input are separate. The word passed
to a verifier includes both the input and the tableau.
-/

namespace PNP.Pure.Tape.Universal

open PNP.Pure.Tape.Index

abbrev Table := Nat → Nat → Nat → Nat → Nat → Nat → Bool

structure Data where
  program : Table
  input : Nat → Bool
  cert : Table

def certSize (L : Nat) := place L 6 0 0 0 0 0

def packLength (R n m : Nat) := headSize R + Lift.width n m

def pack (R : Nat) (d : Description) {n : Nat} (x : Word n) (m : Nat) :
    Word (packLength R n m) :=
  append (headerWord R d) (Lift.encode x m)

def data {M : Nat} (x : Word M) (L R : Nat) : Data where
  program := fun t q a u b w => Lift.stream x (spot R t q a u b w)
  input := fun i => Lift.stream x (headSize R + (3*i+1))
  cert := fun t q a u b w => Lift.stream x (L + place L t q a u b w)

def HeaderOK {M : Nat} (x : Word M) (R : Nat) :=
  Lift.stream x R = false ∧ ∀ i, i < R → Lift.stream x i = true

def GapOK {M : Nat} (x : Word M) (R n : Nat) :=
  Lift.stream x (headSize R + (3*n+2)) = true ∧
    ∀ i, i < n → Lift.stream x (headSize R + (3*i+2)) = false

def Shape {M : Nat} (x : Word M) (L R n : Nat) :=
  L+certSize L = M ∧ 2 ≤ R ∧ R ≤ L ∧ n+n ≤ L ∧ HeaderOK x R ∧ GapOK x R n

def ProgramAt (z : Data) (R : Nat) (d : Description) :=
  ∀ t q a u b w, t < 6 → q ≤ R → a ≤ R → u ≤ R → b ≤ R → w ≤ R →
    z.program t q a u b w = content d t q a u b w

def SourceAt (z : Data) {n : Nat} (x : Word n) :=
  ∀ i, i < n → z.input i = Lift.stream x i

def Written (z : Data) (L : Nat) (p : Table) :=
  ∀ t q a u b w, t < 6 → q ≤ L → a ≤ L → u ≤ L → b ≤ L → w ≤ L →
    z.cert t q a u b w = p t q a u b w

theorem original_le (R n m : Nat) : n ≤ packLength R n m :=
  Nat.le_trans (Lift.width_ge n m) (Nat.le_add_left _ _)

end PNP.Pure.Tape.Universal

#print axioms PNP.Pure.Tape.Universal.original_le
