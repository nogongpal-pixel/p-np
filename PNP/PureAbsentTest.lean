import PNP.PureActual
import PNP.PureTest
import PNP.PureETime

/-!
# A polynomial witness for a missing mark or a short address
-/

namespace PNP.Pure.Tape.TraceBound.Absent

open Universal Cursor

variable {L R N m n : Nat} {z : Word N}


def extra (L : Nat) := certSize L + Binary.span L

theorem extra_poly : Poly extra := certSize_poly.add Test.span_poly

def Unmarked (z : Word N) (L R n : Nat) :=
  Binary.Good z (L+certSize L) L ∧ Good z L R n ∧ Missing z L R (L+certSize L) n

def Parts (z : Word N) (r L R m n : Nat) :=
  L + extra L = N ∧ R = r ∧ GapOK z R m ∧
    12*n ≤ m ∧ (¬ 12*(n+1) ≤ m) ∧ ((¬6 ≤ m) ∨ Unmarked z L R n)

def valid (r : Nat) : Family := fun N z =>
  ∃ L, L ≤ N ∧ ∃ R, R ≤ N ∧ ∃ m, m ≤ N ∧ ∃ n, n ≤ N ∧ Parts z r L R m n

def negative (r : Nat) : Family := fun L u =>
  ∃ f : Word (extra L), valid r _ (append u f)

theorem parts_form {A : Type} {C : Ctx A} {l r k a : A → Nat}
    (R : Nat) (hl : Var C l) (hr : Var C r) (hk : Var C k) (ha : Var C a) :
    Holds C (fun _ z v => Parts z R (l v) (r v) (k v) (a v)) := by
  have t := size_form hl.expr
  have len := (hl.expr.add (t.add (Binary.span_expr hl.expr))).endAt
  have s := hl.expr.add t
  have div := Cursor.number C 12
  have short := ((Cursor.number C 6).le hk).not
  have bad := (Binary.good_holds s hl).and
    ((good_form hl hr ha).and (missing_form hl hr s ha))
  exact len.and ((hr.value R).and ((gap_readable hr hk).and
    (((div.mul ha.expr).le hk).and (((div.mul ha.expr.next).le hk).not.and
      (short.or bad)))))

theorem valid_p (r : Nat) : InP (valid r) := by
  apply Holds.closed
  unfold valid
  apply some_pos
  apply some_pos
  apply some_pos
  apply some_pos
  exact parts_form r (current emptyCtx).prev.prev.prev (current emptyCtx.more).prev.prev
    (current emptyCtx.more.more).prev (current emptyCtx.more.more.more)

theorem negative_np (r : Nat) : InNP (negative r) :=
  ⟨_,extra,valid_p r,extra_poly,fun _ _ => Iff.rfl⟩

end PNP.Pure.Tape.TraceBound.Absent

#print axioms PNP.Pure.Tape.TraceBound.Absent.extra_poly
#print axioms PNP.Pure.Tape.TraceBound.Absent.parts_form
#print axioms PNP.Pure.Tape.TraceBound.Absent.valid_p
#print axioms PNP.Pure.Tape.TraceBound.Absent.negative_np
