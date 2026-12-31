import PNP.PureVerifier

/-!
# Finite control with finitely many positions on the input

A single transition inspects one position, tests zero, reads a bit
or the right boundary, and moves only that position. Positions
saturate at both ends. A decision requires a bounded run to an exit.
-/

namespace PNP.Pure.Tape.Heads

variable {I Q : Type} {n : Nat}

structure Control (I Q : Type) where
  keys : List I
  covers : ∀ i, i ∈ keys
  keyEq : DecidableEq I
  states : List Q
  allStates : ∀ q, q ∈ states
  stateEq : DecidableEq Q
  start : Q
  key : Q → I
  exit : Q → Option Bool
  act : Q → Bool → Option Bool → Q × Move

structure Scene (I Q : Type) where
  label : Q
  pos : I → Nat

def look (x : Word n) (i : Nat) : Option Bool :=
  if h : i < n then some (x ⟨i,h⟩) else none

def shift (n i : Nat) : Move → Nat
  | .left => i.pred
  | .stay => i
  | .right => if i < n then i+1 else i

def put (C : Control I Q) (p : I → Nat) (i : I) (a : Nat) : I → Nat :=
  fun j => @ite Nat (j = i) (C.keyEq j i) a (p j)

def beginAt (C : Control I Q) : Scene I Q := ⟨C.start,fun _ => 0⟩

def next (C : Control I Q) (x : Word n) (s : Scene I Q) : Scene I Q :=
  let i := C.key s.label
  let a := s.pos i
  let v := C.act s.label (a == 0) (look x a)
  ⟨v.1,put C s.pos i (shift n a v.2)⟩

inductive Run (C : Control I Q) (x : Word n) : Scene I Q → Nat → Bool → Prop
  | done {s b} : C.exit s.label = some b → Run C x s 0 b
  | more {s k b} : C.exit s.label = none → Run C x (next C x s) k b → Run C x s (k+1) b

def Bounded (C : Control I Q) (t : Nat → Nat) (F : Family) :=
  ∀ n (x : Word n), ∃ k b, k ≤ t n ∧ Run C x (beginAt C) k b ∧ (F n x ↔ b = true)

theorem begin_zero (C : Control I Q) (i : I) : (beginAt C).pos i = 0 := rfl

end PNP.Pure.Tape.Heads

#print axioms PNP.Pure.Tape.Heads.begin_zero
