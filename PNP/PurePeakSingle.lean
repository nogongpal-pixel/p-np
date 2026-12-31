import PNP.PurePeakMeaning
import PNP.PureLengthCode
import PNP.PureTraceOriginSize

/-!
# Recognizing an exact power on the existing digit sheet

The sheet is already needed for the machine description. A single
marked position in row t forces t to be the power indexed by n.
-/

namespace PNP.Pure.Tape.Peak.Slices

open TraceBound Universal Lift

variable {N n m s t i j k a b p L R I : Nat}
variable {z : Word N}

def Single (z : Word N) (p L n t : Nat) :=
  ∀ j, j ≤ L → (stream z (Binary.slot (LengthCode.base p L) L t+j) = true ↔ j = n)

theorem single_iff (h : Binary.Good z (LengthCode.base p L) L)
    (hn : n ≤ L) (ht : t ≤ L) : Single z p L n t ↔ t = 2^n := by
  have le : t ≤ L+L := Nat.le_trans ht (Nat.le_add_right _ _)
  have bit := fun j (hj : j ≤ L) => Binary.good_bits h le hj
  have exactBit (j : Nat) : dig (2^n) j = true ↔ j = n := by
    cases Nat.decEq j n with
    | isTrue e =>
      subst j
      exact ⟨fun _ => rfl,fun _ => Binary.endpoint_high _⟩
    | isFalse ne =>
      exact ⟨fun b => False.elim (Bool.false_ne_true
        ((Origin.off_power n j (Ne.symm ne)).symm.trans b)),fun eq => (ne eq).elim⟩
  refine ⟨fun correct => ?_,fun eq j hj => (bit_congr (bit j hj)).trans (eq ▸ exactBit j)⟩
  have one := Binary.val_at (Nat.le_trans ht (Nat.le_of_lt Nat.lt_two_pow_self)) bit
  have two := Binary.val_at (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) hn)
    (fun j hj => bits_eq ((correct j hj).trans (exactBit j).symm))
  exact one.symm.trans two

open Cursor

variable {A : Type} {C : Ctx A} {h u d k' : A → Nat}

theorem single_form (a : Var C h) (b : Var C u) (c : Var C d) (w : Var C k') :
    Holds C (fun _ z v => Single z (h v) (u v) (d v) (k' v)) := by
  unfold Single
  apply b.upTo
  have bit := Binary.slot_expr (LengthCode.base_expr a.expr b.expr) b.expr w.expr
  exact (bit.prev.add (current C).expr).bit.iff ((current C).eq c.prev)

theorem poly_form {P : Nat → Nat} (hp : Poly P) (a : Var C h) :
    Expr C (fun v => P (h v)) := by
  induction hp with
  | constant i => exact Cursor.number _ i
  | variableN => exact a.expr
  | add _ _ i j => exact i.add j
  | mul _ _ i j => exact i.mul j

variable {Q Γ : Type} (M : Machine Q Γ) (T : Nat → Nat)

def valid : Family := fun N z =>
  ∃ n, n ≤ N ∧ ∃ t, t ≤ N ∧ ∃ p, p ≤ N ∧ ∃ L, L ≤ N ∧
    ∃ R, R ≤ N ∧ ∃ I, I ≤ N ∧
    width n t = p ∧ LengthCode.bound M T p = L ∧
    R = LengthCode.radix M ∧ I = LengthCode.number M (LengthCode.radix M) ∧
    Gap z n ∧ Single z p L n t ∧ LengthCode.Test z p L R I

theorem valid_p (poly : Poly T) : InP (valid M T) := by
  apply Holds.closed
  unfold valid
  apply some_pos
  apply some_pos
  apply some_pos
  apply some_pos
  apply some_pos
  apply some_pos
  have n := (current emptyCtx).prev.prev.prev.prev.prev
  have t := (current emptyCtx.more).prev.prev.prev.prev
  have p := (current emptyCtx.more.more).prev.prev.prev
  have l := (current emptyCtx.more.more.more).prev.prev
  have r := (current emptyCtx.more.more.more.more).prev
  have i := current emptyCtx.more.more.more.more.more
  have size := ((Cursor.number _ 3).mul (n.expr.add t.expr)).eq p
  have time := (poly_form (LengthCode.bound_poly M poly) p).eq l
  exact size.and (time.and ((r.value _).and ((i.value _).and ((gap_form n).and
    ((single_form p l n t).and (LengthCode.test_read p l r i))))))

end PNP.Pure.Tape.Peak.Slices

#print axioms PNP.Pure.Tape.Peak.Slices.single_iff
#print axioms PNP.Pure.Tape.Peak.Slices.single_form
#print axioms PNP.Pure.Tape.Peak.Slices.poly_form
#print axioms PNP.Pure.Tape.Peak.Slices.valid_p
