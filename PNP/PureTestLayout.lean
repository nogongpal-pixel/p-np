import PNP.PureGate
import PNP.PureTraceReplies
import PNP.PureTraceTrial
import PNP.PureTraceCone

/-!
# Two polynomial certificate blocks

The outer block codes a circuit with at most s gates on six blocks
of n+1 pins. The inner block can exhibit an error by requesting the
outputs for fifteen addresses, with complete gate readings for each.
Empty fields and labels outside the intended shape are covered.
-/

namespace PNP.Pure.Tape.TraceBound.Test

open Universal Lift

variable {N A U n s R : Nat} {z : Word N} {w : Word A} {x : Word n}

def outer (A : Nat) := Gate.tableSize A A

def inner (U : Nat) := Binary.span U + 15 * Gate.rowSpan U U

def total (A : Nat) := A + outer A

theorem outer_poly : Poly outer := Gate.tableSize_poly .variableN .variableN

theorem span_poly : Poly Binary.span :=
  ((Poly.variableN.add .variableN).add (.constant 1)).mul (Poly.variableN.add (.constant 1))

theorem inner_poly : Poly inner :=
  span_poly.add ((Poly.constant 15).mul (Gate.rowSpan_poly .variableN .variableN))

theorem row_le (hn : n ≤ A) (hs : s ≤ A) :
    Gate.rowSpan n s ≤ Gate.rowSpan A A :=
  Nat.succ_le_succ (Nat.add_le_add (Nat.add_le_add_right
    (Nat.mul_le_mul_left 6 (Nat.succ_le_succ hn)) 2) hs)

theorem room_outer (hn : n ≤ A) (hs : s ≤ A) : Gate.tableSize n s ≤ outer A :=
  Nat.mul_le_mul (Nat.succ_le_succ hs) (Nat.mul_le_mul_right _ (row_le hn hs))

theorem room_inner (hn : n ≤ U) (hs : s ≤ U) :
    Binary.span n + 15 * Gate.rowSpan n s ≤ inner U :=
  Nat.add_le_add (lengths_increase span_poly hn) (Nat.mul_le_mul_left _ (row_le hn hs))

def Leader (z : Word N) (R : Nat) :=
  stream z (3*R+1) = false ∧ ∀ i, i < R → stream z (3*i+1) = true

def Shape (z : Word N) (A n s R : Nat) :=
  0 < s ∧ A = width (n+n) s ∧ Gap z (n+n) ∧
    2 ≤ R ∧ headSize R ≤ n ∧ Leader z R

def Place (_z : Word N) (A U : Nat) :=
  A + outer A = U ∧ U + inner U = N

def Line (U n s r : Nat) := Trial.row (U+Binary.span n) (Gate.rowSpan n s) r

def Demand (z : Word N) (A U n s R : Nat) :=
  (Binary.Good z U n ∧ ∀ r, r < 15 → Gate.Eval z A n s (Line U n s r)) →
    Trial.Checks z n R U (U+Binary.span n) (Gate.rowSpan n s) (Gate.outOff n s)

def clean : Family :=
  fun N z => ∃ A, A ≤ N ∧ ∃ U, U ≤ N ∧ ∃ n, n ≤ N ∧ ∃ s, s ≤ N ∧ ∃ R, R ≤ N ∧
    Place z A U ∧ Shape z A n s R ∧ Gate.Valid z A n s ∧ Demand z A U n s R

def bad : Family :=
  fun U u => ∃ y : Word (inner U), ¬clean (U+inner U) (append u y)

theorem place_unique {a u : Nat} (ok : Place z A U) (ok' : Place z a u) :
    A = a ∧ U = u := by
  have size := split_unique inner_poly (ok.2.trans ok'.2.symm)
  exact ⟨split_unique outer_poly (ok.1.trans (size.trans ok'.1.symm)),size⟩

theorem standard_place (w : Word A) (f : Word (outer A)) (y : Word (inner (total A))) :
    Place (append (append w f) y) A (total A) := ⟨rfl,rfl⟩

end PNP.Pure.Tape.TraceBound.Test

#print axioms PNP.Pure.Tape.TraceBound.Test.outer_poly
#print axioms PNP.Pure.Tape.TraceBound.Test.span_poly
#print axioms PNP.Pure.Tape.TraceBound.Test.inner_poly
#print axioms PNP.Pure.Tape.TraceBound.Test.row_le
#print axioms PNP.Pure.Tape.TraceBound.Test.room_outer
#print axioms PNP.Pure.Tape.TraceBound.Test.room_inner
#print axioms PNP.Pure.Tape.TraceBound.Test.place_unique
#print axioms PNP.Pure.Tape.TraceBound.Test.standard_place
