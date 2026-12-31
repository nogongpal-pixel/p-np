import PNP.PureBinaryDigits
import PNP.PureWindowLooseLog

/-!
# Realizing the table of small indices

Each row has n+1 bits. The bound n+n ≤ 2^n includes n = 0.
-/

namespace PNP.Pure.Tape.TraceBound.Binary

open PNP.Pure.Tape.Universal PNP.Pure.Tape.Cursor

variable {M t n i j q : Nat} {z : Word M}

theorem within_span (hq : q ≤ n+n) (hj : j ≤ n) :
    q*(n+1)+j < span n :=
  put_below (Nat.lt_succ_of_le hq) hj

theorem slot_lt (t : Nat) (hq : q ≤ n+n) (hj : j ≤ n) :
    slot t n q+j < t+span n := by
  unfold slot
  rw [Nat.add_assoc]
  exact Nat.add_lt_add_left (within_span hq hj) t

theorem sheet_at (hq : q ≤ n+n) (hj : j ≤ n) :
    Lift.stream (sheet n) (q*(n+1)+j) = dig q j := by
  refine (Lift.in_word (sheet n) (within_span hq hj)).trans ?_
  change dig (readDigit n (Universal.put n q j)).1 (readDigit n (Universal.put n q j)).2 = _
  rw [read_put _ hj]

theorem good_of_sheet
    (bits : ∀ j, j < span n → Lift.stream z (t+j) = Lift.stream (sheet n) j) :
    Good z t n := by
  intro q hq
  apply val_at (Nat.le_trans hq (Window.Loose.doubled_le n))
  intro j hj
  unfold slot
  rw [Nat.add_assoc]
  exact (bits _ (within_span hq hj)).trans (sheet_at hq hj)

theorem good_bits (h : Good z t n) (hq : q ≤ n+n) (hj : j ≤ n) :
    Lift.stream z (slot t n q+j) = dig q j :=
  (dig_at _ _ hj).symm.trans (congrArg (fun v => dig v j) (h q hq))

variable {A : Type} {C : Ctx A} {u v w : A → Nat}

theorem slot_expr (ht : Expr C u) (hn : Expr C v) (hq : Expr C w) :
    Expr C (fun x => slot (u x) (v x) (w x)) :=
  ht.add (hq.mul hn.next)

theorem span_expr (hn : Expr C v) : Expr C (fun x => span (v x)) :=
  (hn.add hn).next.mul hn.next

end PNP.Pure.Tape.TraceBound.Binary

#print axioms PNP.Pure.Tape.TraceBound.Binary.within_span
#print axioms PNP.Pure.Tape.TraceBound.Binary.slot_lt
#print axioms PNP.Pure.Tape.TraceBound.Binary.sheet_at
#print axioms PNP.Pure.Tape.TraceBound.Binary.good_of_sheet
#print axioms PNP.Pure.Tape.TraceBound.Binary.good_bits
#print axioms PNP.Pure.Tape.TraceBound.Binary.slot_expr
#print axioms PNP.Pure.Tape.TraceBound.Binary.span_expr
