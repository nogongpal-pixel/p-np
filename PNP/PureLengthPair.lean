import PNP.PureHierarchyPrefix
import PNP.PureBinary

/-!
# A polynomial pairing with an explicit first summand

Numbers with coordinate sum s lie in the interval from (s+1)^2
through (s+1)^2+s. Encoding the input length as the first coordinate
makes the remaining summand a legal polynomial certificate length.
-/

namespace PNP.Pure.Tape.LengthCode

open Cursor

def room (a b : Nat) := (a+b+1)*(a+b+1)

def pair (a b : Nat) := a + room a b

theorem fits (a b : Nat) : b ≤ room a b := by
  have le := Nat.le_trans (Nat.le_add_left b a) (Nat.le_succ (a+b))
  exact Nat.le_trans le (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
    (Nat.mul_le_mul_right _ (Nat.zero_lt_succ _)))

theorem sum_le (a b : Nat) : a+b ≤ pair a b :=
  Nat.add_le_add_left (fits a b) a

theorem left_le (a b : Nat) : a ≤ pair a b := Nat.le_add_right _ _

theorem right_le (a b : Nat) : b ≤ pair a b :=
  Nat.le_trans (fits a b) (Nat.le_add_left _ _)

variable {a b c d : Nat}

theorem gap (lt : a+b < c+d) : pair a b < pair c d := by
  let s := a+b+1
  have low : a + s*s ≤ (s+1)*s := by
    rw [Nat.succ_mul s s, Nat.add_comm a (s*s)]
    exact Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right a b) (Nat.le_succ _)) _
  have step := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self s) (Nat.zero_lt_succ s)
  have h := Nat.succ_lt_succ lt
  have high : (s+1)*(s+1) ≤ room c d := Nat.mul_le_mul h h
  exact Nat.lt_of_le_of_lt low
    (Nat.lt_of_lt_of_le step (Nat.le_trans high (Nat.le_add_left _ _)))

theorem unpair (eq : pair a b = pair c d) : a = c ∧ b = d := by
  have sums : a+b = c+d :=
    Nat.le_antisymm (Nat.le_of_not_lt fun h => Nat.ne_of_lt (gap h) eq.symm)
      (Nat.le_of_not_lt fun h => Nat.ne_of_lt (gap h) eq)
  have coords : a = c := by
    unfold pair room at eq
    rw [sums, Nat.add_comm a, Nat.add_comm c ((c+d+1)*(c+d+1))] at eq
    exact DiagonalTime.unprefix eq
  subst c
  exact ⟨rfl, DiagonalTime.unprefix sums⟩

theorem room_poly {f g : Nat → Nat} (u : Poly f) (v : Poly g) :
    Poly (fun i => room (f i) (g i)) :=
  have e := (u.add v).add (.constant 1)
  e.mul e

theorem pair_poly {f g : Nat → Nat} (u : Poly f) (v : Poly g) :
    Poly (fun i => pair (f i) (g i)) :=
  u.add (room_poly u v)

theorem pair_expr {A : Type} {C : Ctx A} {f g : A → Nat}
    (u : Expr C f) (v : Expr C g) :
    Expr C (fun x => pair (f x) (g x)) :=
  have e := (u.add v).next
  u.add (e.mul e)

end PNP.Pure.Tape.LengthCode

#print axioms PNP.Pure.Tape.LengthCode.fits
#print axioms PNP.Pure.Tape.LengthCode.sum_le
#print axioms PNP.Pure.Tape.LengthCode.left_le
#print axioms PNP.Pure.Tape.LengthCode.right_le
#print axioms PNP.Pure.Tape.LengthCode.gap
#print axioms PNP.Pure.Tape.LengthCode.unpair
#print axioms PNP.Pure.Tape.LengthCode.room_poly
#print axioms PNP.Pure.Tape.LengthCode.pair_poly
#print axioms PNP.Pure.Tape.LengthCode.pair_expr
