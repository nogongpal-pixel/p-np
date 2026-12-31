import PNP.PureTraceFlat
import PNP.PureBinary
import PNP.PureUniversalAction

/-!
# Reading one binary address from the encoded source

The small-index sheet uses L+1 bits per field. The input field has
n+1 bits. Every bit above n is checked for zero, so a large index
cannot match the input merely by sharing its low-order bits.
-/

namespace PNP.Pure.Tape.TraceBound.Address

open PNP.Pure.Tape.Universal PNP.Pure.Tape.Cursor

variable {N m S R L n k v : Nat} {z : Word N} {y : Word m}

def At (z : Word N) (S R L n k v : Nat) :=
  ∀ j, j ≤ L →
    (j ≤ n → Lift.stream z (Binary.slot S L v + j) =
      Lift.stream z (headSize R + (3 * Universal.put n k j + 1))) ∧
    (n < j → Lift.stream z (Binary.slot S L v + j) = false)

theorem digit_bound (y : Word m) (n k : Nat) : digitWord y n k < 2^(n+1) :=
  value_lt (fun j : Fin (n+1) => Lift.stream y (Universal.put n k j.val))

theorem digit_at (y : Word m) (k : Nat) {j : Nat} (hj : j ≤ n) :
    dig (digitWord y n k) j = Lift.stream y (Universal.put n k j) :=
  Binary.num_dig _ (Nat.lt_succ_of_le hj)

theorem at_iff (h : Binary.Good z S L) (hv : v ≤ L) (hn : n ≤ L)
    (read : ∀ i, i < 6*(n+1) →
      Lift.stream z (headSize R + (3*i+1)) = Lift.stream y i)
    (hk : k < 6) : At z S R L n k v ↔ digitWord y n k = v := by
  have large := Nat.le_trans hv (Nat.le_add_right L L)
  have bit : ∀ j, j ≤ n → dig (digitWord y n k) j =
      Lift.stream z (headSize R + (3 * Universal.put n k j + 1)) :=
    fun j hj => (digit_at y k hj).trans (read _ (put_below hk hj)).symm
  constructor
  · intro checked
    have enough := Nat.lt_of_lt_of_le (digit_bound y n k)
      (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) (Nat.succ_le_succ hn))
    refine (Binary.value_dig _ _ enough).symm.trans (Eq.trans ?_ (h v large))
    change Binary.num (L+1) (dig (digitWord y n k)) =
      Binary.num (L+1) (fun j => Lift.stream z (Binary.slot S L v + j))
    apply Binary.num_eq.mpr
    intro j hj
    have row := checked j (Nat.le_of_lt_succ hj)
    if low : j ≤ n then
      exact (bit _ low).trans (row.1 low).symm
    else
      have upper := Nat.lt_of_not_ge low
      exact (beyond (digit_bound y n k) upper).trans (row.2 upper).symm
  · intro eq j hj
    have row := (Binary.good_bits h large hj).trans
      (congrArg (fun u => dig u j) eq.symm)
    exact ⟨fun low => row.trans (bit _ low),
      fun high => row.trans (beyond (digit_bound y n k) high)⟩

section

variable {A : Type} {C : Ctx A} {s r l d i : A → Nat}

theorem at_form (hs : Expr C s) (hr : Expr C r) (hl : Var C l) (hn : Var C d)
    (k : Nat) (hv : Var C i) :
    Holds C (fun _ z x => At z (s x) (r x) (l x) (d x) k (i x)) := by
  have j := current C
  have left := ((Binary.slot_expr hs hl.expr hv.expr).prev.add j.expr).bit
  have pos := put_form hn.prev.expr (Cursor.number C.more k) j.expr
  have right := (slot_form hr.prev pos 1).bit
  unfold At
  apply hl.upTo
  apply Holds.and
  · apply (j.le hn.prev).imp
    exact (left.iff right).congr fun _ _ _ => ⟨bit_congr,bool_agree⟩
  · exact (hn.prev.lt j).imp left.falseBit

end

end PNP.Pure.Tape.TraceBound.Address

#print axioms PNP.Pure.Tape.TraceBound.Address.digit_bound
#print axioms PNP.Pure.Tape.TraceBound.Address.digit_at
#print axioms PNP.Pure.Tape.TraceBound.Address.at_iff
#print axioms PNP.Pure.Tape.TraceBound.Address.at_form
