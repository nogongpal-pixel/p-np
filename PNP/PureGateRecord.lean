import PNP.PureTraceAddress
import PNP.PureContextVar

/-!
# Topologically ordered circuit records

The row stores the input pins in axis-major order, two constant wires,
one bit for each gate and a final output bit. Each instruction has two
unary selectors. Only indices strictly before its destination count.
The output instruction copies its first source without a charge.
-/

namespace PNP.Pure.Tape.TraceBound.Gate

open Cursor

abbrev Bits := Nat → Bool

def raw (n : Nat) := 6 * (n+1)

def slot (n i : Nat) := raw n + 2 + i

def outOff (n s : Nat) := slot n s

def rowSpan (n s : Nat) := outOff n s + 1

def stride (n s : Nat) := rowSpan n s * 2

def tableSize (n s : Nat) := (s+1) * stride n s

def index {n : Nat} (p : Pin n) := p.1.val * (n+1) + p.2.val

def lane (b : Bool) : Nat := if b then 1 else 0

def tag (n s i : Nat) (b : Bool) := i * stride n s + lane b

def mark (n s i : Nat) (b : Bool) (j : Nat) := i * stride n s + ((j+1)*2 + lane b)

def Flag (n s : Nat) (T : Bits) (i : Nat) (b : Bool) (j : Nat) :=
  j < slot n i ∧ T (mark n s i b j) = true

def Single (n s : Nat) (T : Bits) (i : Nat) (b : Bool) (j : Nat) :=
  Flag n s T i b j ∧ ∀ a, Flag n s T i b a → a = j

def Design (n s : Nat) (T : Bits) :=
  ∀ i, i ≤ s → (∃ a, Single n s T i false a) ∧ (∃ b, Single n s T i true b)

def logic (g o a b : Bool) : Bool := if g then (if o then a || b else a && b) else !a

def Row (n s : Nat) (T v : Bits) :=
  v (raw n) = false ∧ v (raw n+1) = true ∧
  (∀ i, i < s → ∀ a, Flag n s T i false a → ∀ b, Flag n s T i true b →
    v (slot n i) = logic (T (tag n s i false)) (T (tag n s i true)) (v a) (v b)) ∧
  ∀ a, Flag n s T s false a → v (outOff n s) = v a

def OnPins (n : Nat) (v : Bits) (u : Input (Pin n)) := ∀ p, v (index p) = u p

def Presents (n s : Nat) (T : Bits) (p : Program (Pin n)) :=
  (∀ u, ∃ v, OnPins n v u ∧ Row n s T v) ∧
  ∀ u v, OnPins n v u → Row n s T v → v (outOff n s) = output p u

variable {M : Nat}

def field (z : Word M) (base : Nat) : Bits := fun i => Lift.stream z (base+i)

def Writes (z : Word M) (base len : Nat) (T : Bits) :=
  ∀ i, i < len → Lift.stream z (base+i) = T i

def pins (z : Word M) (n row : Nat) : Input (Pin n) :=
  fun p => Lift.stream z (row + (p.1.val*(n+1) + p.2.val))

def outputAt (z : Word M) (row n s : Nat) := Lift.stream z (row + outOff n s)

def Valid (z : Word M) (base n s : Nat) := Design n s (field z base)

def Eval (z : Word M) (base n s row : Nat) := Row n s (field z base) (field z row)

variable {A : Type} {C : Ctx A} {n s i r : A → Nat}

theorem raw_expr (a : Expr C n) : Expr C (fun u => raw (n u)) :=
  (Cursor.number C 6).mul a.next

theorem slot_expr (a : Expr C n) (b : Expr C i) :
    Expr C (fun u => slot (n u) (i u)) :=
  ((raw_expr a).add (Cursor.number C 2)).add b

theorem outOff_expr (a : Expr C n) (b : Expr C s) :
    Expr C (fun u => outOff (n u) (s u)) :=
  slot_expr a b

theorem rowSpan_expr (a : Expr C n) (b : Expr C s) :
    Expr C (fun u => rowSpan (n u) (s u)) :=
  (outOff_expr a b).next

theorem stride_expr (a : Expr C n) (b : Expr C s) :
    Expr C (fun u => stride (n u) (s u)) :=
  (rowSpan_expr a b).mul (Cursor.number C 2)

theorem tableSize_expr (a : Expr C n) (b : Expr C s) :
    Expr C (fun u => tableSize (n u) (s u)) :=
  b.next.mul (stride_expr a b)

theorem outputAt_holds (v : Expr C r) (a : Expr C n) (b : Expr C s) :
    Holds C (fun _ z u => outputAt z (r u) (n u) (s u) = true) :=
  (v.add (outOff_expr a b)).bit

variable {f g : Nat → Nat}

theorem outOff_poly (a : Poly f) (b : Poly g) :
    Poly (fun i => outOff (f i) (g i)) :=
  .add (.add (.mul (.constant 6) (.add a (.constant 1))) (.constant 2)) b

theorem rowSpan_poly (a : Poly f) (b : Poly g) :
    Poly (fun i => rowSpan (f i) (g i)) :=
  .add (outOff_poly a b) (.constant 1)

theorem tableSize_poly (a : Poly f) (b : Poly g) :
    Poly (fun i => tableSize (f i) (g i)) :=
  .mul (.add b (.constant 1)) (.mul (rowSpan_poly a b) (.constant 2))

end PNP.Pure.Tape.TraceBound.Gate

#print axioms PNP.Pure.Tape.TraceBound.Gate.raw_expr
#print axioms PNP.Pure.Tape.TraceBound.Gate.slot_expr
#print axioms PNP.Pure.Tape.TraceBound.Gate.outOff_expr
#print axioms PNP.Pure.Tape.TraceBound.Gate.rowSpan_expr
#print axioms PNP.Pure.Tape.TraceBound.Gate.stride_expr
#print axioms PNP.Pure.Tape.TraceBound.Gate.tableSize_expr
#print axioms PNP.Pure.Tape.TraceBound.Gate.outputAt_holds
#print axioms PNP.Pure.Tape.TraceBound.Gate.outOff_poly
#print axioms PNP.Pure.Tape.TraceBound.Gate.rowSpan_poly
#print axioms PNP.Pure.Tape.TraceBound.Gate.tableSize_poly
