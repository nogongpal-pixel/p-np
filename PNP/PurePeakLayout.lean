import PNP.PurePeakCompare
import PNP.PureCostData

/-!
# The three blocks for a maximal truth table

The first block fixes a table, a threshold, and a sheet of digits.
A challenge contains another table and an alleged smaller circuit
for the first. The last block contains a circuit for the other table.

Addresses in the three blocks refer to the whole concatenation.
A witness from a later block cannot change the threshold marker.
-/

namespace PNP.Pure.Tape.Peak

open TraceBound Universal Lift

variable {N n m s t i j k a b : Nat}


def flags (L : Nat) := 4*L+1

def sheetAt (L : Nat) := L + (L + flags L)

def offer (L : Nat) := L + flags L + Binary.span L

def contest (U : Nat) := U + Cert.amount U

theorem offer_poly : Poly offer :=
  (Poly.variableN.add (((Poly.constant 4).mul .variableN).add (.constant 1))).add Test.span_poly

theorem contest_poly : Poly contest := Poly.variableN.add Cert.amount_poly

def Layout (N L U W : Nat) :=
  L + offer L = U ∧ U + contest U = W ∧ W + Cert.amount W = N

def Address (z : Word N) (L n i : Nat) :=
  ∀ j, j < n → stream z (3*j+1) = stream z (Binary.slot (sheetAt L) L i+j)

def Positive (z : Word N) (L n t : Nat) :=
  ∃ i, i < t ∧ Address z L n i ∧ stream z (L+i) = true

def Offer (z : Word N) (L n t s : Nat) :=
  width n t = L ∧ Gap z n ∧ (¬ flags L ≤ s) ∧ First z (L+L) s ∧
    Binary.Good z (sheetAt L) L ∧ Positive z L n t

def Challenge (z : Word N) (L U n t s : Nat) :=
  ∃ a, a < s ∧ Cert.Valid z L (sheetAt L) (U+U) L n t a

def Reply (z : Word N) (L U W n t s : Nat) :=
  ∃ a, a ≤ s ∧ (Before t (Gate.field z U) (Gate.field z L) → a < s) ∧
    Cert.Valid z L (sheetAt L) W U n t a

def check : Family := fun N z =>
  ∃ L, L ≤ N ∧ ∃ U, U ≤ N ∧ ∃ W, W ≤ N ∧
    ∃ n, n ≤ N ∧ ∃ t, t ≤ N ∧ ∃ s, s ≤ N ∧
      Layout N L U W ∧ Offer z L n t s ∧ ¬ Challenge z L U n t s ∧ Reply z L U W n t s

def request := exBlock offer (allBlock contest (exBlock Cert.amount check))

def maximal : Family := Transfer.preimage request (fun n => 2^n)

variable {U W L M V A : Nat}

theorem Layout.unique (one : Layout N L U W) (two : Layout N M V A) :
    L = M ∧ U = V ∧ W = A := by
  have w := split_unique Cert.amount_poly (one.2.2.trans two.2.2.symm)
  have u := split_unique contest_poly (one.2.1.trans (w.trans two.2.1.symm))
  exact ⟨split_unique offer_poly (one.1.trans (u.trans two.1.symm)),u,w⟩

theorem width_second (n t : Nat) : t ≤ width n t :=
  Nat.le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ 2))

theorem before_sheet (L : Nat) : L+L+flags L = sheetAt L :=
  Nat.add_assoc _ _ _

theorem sheet_end (L : Nat) : sheetAt L + Binary.span L = L + offer L :=
  Nat.add_assoc L _ _

theorem sheet_ge (L : Nat) : sheetAt L ≤ L + offer L :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (sheet_end L))

theorem flags_le (L : Nat) : flags L ≤ L + offer L :=
  Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans
    (Nat.le_of_eq (before_sheet L)) (sheet_ge L))

theorem table_inside (le : t ≤ L) : L+t ≤ L+offer L :=
  Nat.add_le_add_left (Nat.le_trans le (Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_add_right _ _))) _

theorem lengths (a : Layout N L U W) :
    L ≤ U ∧ U ≤ W ∧ W ≤ N :=
  ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq a.1),
   Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq a.2.1),
   Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq a.2.2)⟩

end PNP.Pure.Tape.Peak

#print axioms PNP.Pure.Tape.Peak.offer_poly
#print axioms PNP.Pure.Tape.Peak.contest_poly
#print axioms PNP.Pure.Tape.Peak.Layout.unique
#print axioms PNP.Pure.Tape.Peak.width_second
#print axioms PNP.Pure.Tape.Peak.before_sheet
#print axioms PNP.Pure.Tape.Peak.sheet_end
#print axioms PNP.Pure.Tape.Peak.sheet_ge
#print axioms PNP.Pure.Tape.Peak.flags_le
#print axioms PNP.Pure.Tape.Peak.table_inside
#print axioms PNP.Pure.Tape.Peak.lengths
