import PNP.PurePeakChoice
import PNP.PureBinary

/-!
# A single design and one evaluation row per assignment

The design is followed by t rows. Each of the six input lanes repeats
the same n table-index bits and ends with a false pin. The actual
row length depends on n and s. The capacity amount D uses the common
upper bound D on n, s and the number t of assignments.
-/

namespace PNP.Pure.Tape.Peak.Cert

open TraceBound Universal Lift

def amount (D : Nat) := Gate.tableSize D D + D * Gate.rowSpan D D

def rowAt (base n s i : Nat) := base + (Gate.tableSize n s + i * Gate.rowSpan n s)

def Lanes {M : Nat} (z : Word M) (L S row n i : Nat) :=
  ∀ a, a < 6 →
    (∀ j, j < n → stream z (row + (a*(n+1)+j)) = stream z (Binary.slot S L i+j)) ∧
    stream z (row + (a*(n+1)+n)) = false

def Valid {M : Nat} (z : Word M) (L S base f n t s : Nat) : Prop :=
  Gate.Valid z base n s ∧
  ∀ i, i < t →
    Gate.Eval z base n s (rowAt base n s i) ∧
    Lanes z L S (rowAt base n s i) n i ∧
    Gate.outputAt z (rowAt base n s i) n s = stream z (f+i)

theorem amount_poly : Poly amount :=
  (Gate.tableSize_poly .variableN .variableN).add
    (Poly.variableN.mul (Gate.rowSpan_poly .variableN .variableN))

theorem amount_expr {A : Type} {C : Cursor.Ctx A} {D : A → Nat}
    (d : Cursor.Expr C D) : Cursor.Expr C (fun v => amount (D v)) :=
  (Gate.tableSize_expr d d).add (d.mul (Gate.rowSpan_expr d d))

end PNP.Pure.Tape.Peak.Cert

#print axioms PNP.Pure.Tape.Peak.Cert.amount_poly
#print axioms PNP.Pure.Tape.Peak.Cert.amount_expr
