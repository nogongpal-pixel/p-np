import PNP.PureCounterReport

/-!
# Bounded position arithmetic in the cursor model

The registers named in a test may coincide. The relations use ordinary
natural addition and multiplication, including when the result exceeds
the input length. All protected positions are restored on both outcomes.
-/

namespace PNP.Pure.Tape.Cursor

open Counter

theorem reg_le {i j k : Nat} (a : i < k) (b : j < k) :
    Checks k (fun _ _ e => e i ≤ e j) :=
  (pays_reg a).le b

theorem reg_eq {i j k : Nat} (a : i < k) (b : j < k) :
    Checks k (fun _ _ e => e i = e j) :=
  (pays_reg a).equal b

theorem reg_succ {i j k : Nat} (a : i < k) (b : j < k) :
    Checks k (fun _ _ e => e i + 1 = e j) :=
  (pays_reg a).remainder b (probe_one k)

theorem reg_add {i j r k : Nat} (a : i < k) (b : j < k) (d : r < k) :
    Checks k (fun _ _ e => e i + e j = e r) :=
  ((pays_reg a).add (pays_reg b)).equal d

theorem reg_mul {i j r k : Nat} (a : i < k) (b : j < k) (d : r < k) :
    Checks k (fun _ _ e => e i * e j = e r) :=
  ((pays_reg a).mul_reg b).equal d

end PNP.Pure.Tape.Cursor

#print axioms PNP.Pure.Tape.Cursor.reg_le
#print axioms PNP.Pure.Tape.Cursor.reg_eq
#print axioms PNP.Pure.Tape.Cursor.reg_succ
#print axioms PNP.Pure.Tape.Cursor.reg_add
#print axioms PNP.Pure.Tape.Cursor.reg_mul
