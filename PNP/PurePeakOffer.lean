import PNP.PurePeakAddress

/-!
# The first block is fixed before any challenge

The leading t bits of this block are the relevant truth table.
The first flag occurs at s. The sheet fixes every queried bit
of an address independently of the later two blocks.
-/

namespace PNP.Pure.Tape.Peak

open TraceBound Universal Lift

variable {N n m s t i j k a b : Nat}

variable {L M U W : Nat} {z : Word N} {v : Word M} {x : Word n} {f : Bits}


def Fixed (z : Word N) (L t s : Nat) (f : Bits) :=
  s < flags L ∧ First z (L+L) s ∧ Binary.Good z (sheetAt L) L ∧ Gate.Writes z L t f

theorem Fixed.offer (fixed : Fixed z L (2^n) s f) (reads : Reads x z)
    (len : width n (2^n) = L) (yes : f (value x) = true) : Offer z L n (2^n) s := by
  have hn := Nat.le_trans (width_ge _ _) (Nat.le_of_eq len)
  have ht := Nat.le_trans (width_second _ _) (Nat.le_of_eq len)
  exact ⟨len,reads.1,Nat.not_le_of_gt fixed.1,fixed.2.1,fixed.2.2.1,
    (positive_iff reads hn ht fixed.2.2.1 fixed.2.2.2).mpr yes⟩

theorem same_first (inside : s < flags L) (first : First z (L+L) s)
    (same : ∀ i, i < L+offer L → stream v i = stream z i) :
    First v (L+L) s :=
  first.move inside (fun _ lt => same _ <| Nat.lt_of_lt_of_le (Nat.add_lt_add_left lt _)
    (Nat.le_trans (Nat.le_of_eq (before_sheet L)) (sheet_ge L)))

theorem written_left (x : Word n) (y : Word m)
    (w : Gate.Writes z b (n+m) (stream (append x y))) :
    Gate.Writes z b n (stream x) :=
  fun _ hi => (w _ (Nat.lt_add_right _ hi)).trans (stream_left x y hi)

theorem written_right (x : Word n) (y : Word m)
    (w : Gate.Writes z b (n+m) (stream (append x y))) :
    Gate.Writes z (b+n) m (stream y) := by
  intro i hi
  rw [Nat.add_assoc]
  exact (w _ (Nat.add_lt_add_left hi _)).trans (stream_right x y hi)

theorem written_prefix (w : Gate.Writes z b k f) (le : t ≤ k) :
    Gate.Writes z b t f :=
  fun _ hi => w _ (Nat.lt_of_lt_of_le hi le)

def single (s i : Nat) : Bool := decide (s = i)

def sent (L s : Nat) (f : Bits) : Word (offer L) :=
  append (append (takeWord f L) (takeWord (single s) (flags L))) (Binary.sheet L)

theorem first_of_single (small : s < k)
    (w : Gate.Writes z b k (stream (takeWord (single s) k))) : First z b s := by
  have atFlag : ∀ i, i < k → stream z (b+i) = single s i :=
    fun _ hi => (w _ hi).trans (in_word _ hi)
  refine ⟨(atFlag s small).trans (decide_eq_true rfl),?_⟩
  intro i hi
  exact (atFlag i (Nat.lt_trans hi small)).trans (decide_eq_false (Nat.ne_of_gt hi))

theorem fixed_sent (room : t ≤ L) (bound : s ≤ 4*t)
    (w : Gate.Writes z L (offer L) (stream (sent L s f))) :
    Fixed z L t s f := by
  let x := takeWord f L
  let y := takeWord (single s) (flags L)
  have both := written_left (append x y) (Binary.sheet L) w
  have cols := written_left x y both
  have flag := written_right x y both
  have sheet := written_right (append x y) (Binary.sheet L) w
  have small : s < flags L := Nat.lt_succ_of_le (Nat.le_trans bound (Nat.mul_le_mul_left 4 room))
  refine ⟨small,first_of_single small flag,Binary.good_of_sheet sheet,?_⟩
  intro i hi
  have lt := Nat.lt_of_lt_of_le hi room
  exact (cols i lt).trans (in_word x lt)

theorem written_field (w : Gate.Writes z b t f) : Agree t (Gate.field z b) f := w

theorem earlier {g : Bits} (u : Gate.Writes z a t g) (v : Gate.Writes z b t f) :
    Before t (Gate.field z a) (Gate.field z b) ↔ Before t g f :=
  ⟨fun e => e.change u v,fun e => e.change (written_field u).symm (written_field v).symm⟩

end PNP.Pure.Tape.Peak

#print axioms PNP.Pure.Tape.Peak.Fixed.offer
#print axioms PNP.Pure.Tape.Peak.same_first
#print axioms PNP.Pure.Tape.Peak.written_left
#print axioms PNP.Pure.Tape.Peak.written_right
#print axioms PNP.Pure.Tape.Peak.written_prefix
#print axioms PNP.Pure.Tape.Peak.first_of_single
#print axioms PNP.Pure.Tape.Peak.fixed_sent
#print axioms PNP.Pure.Tape.Peak.written_field
#print axioms PNP.Pure.Tape.Peak.earlier
