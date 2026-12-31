import PNP.PureGateBounds

/-!
# Restriction to bounded record fields

Only entries below the stated widths can affect the validity test or row
equations. This remains true when the field is read at a shifted address.
-/

namespace PNP.Pure.Tape.TraceBound.Gate

def Agree (k : Nat) (v w : Bits) := ∀ i, i < k → v i = w i

variable {n s i j : Nat} {b : Bool} {T U v w : Bits}

theorem Agree.symm {k : Nat} (h : Agree k v w) : Agree k w v := fun i a => (h i a).symm

theorem Agree.flag (h : Agree (tableSize n s) T U) (e : i ≤ s)
    (f : Flag n s T i b j) : Flag n s U i b j :=
  ⟨f.1, (h _ (mark_lt e b f.1)).symm.trans f.2⟩

theorem Agree.single (h : Agree (tableSize n s) T U) (e : i ≤ s)
    (f : Single n s T i b j) : Single n s U i b j :=
  ⟨h.flag e f.1, fun a ha => f.2 a (h.symm.flag e ha)⟩

theorem Agree.design (h : Agree (tableSize n s) T U)
    (d : Design n s T) : Design n s U := by
  intro i e
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := d i e
  exact ⟨⟨a, h.single e ha⟩, ⟨b, h.single e hb⟩⟩

theorem Agree.row (h : Agree (tableSize n s) T U) (g : Agree (rowSpan n s) v w)
    (r : Row n s T v) : Row n s U w := by
  obtain ⟨zero, one, calcBit, readOut⟩ := r
  refine ⟨(g _ (Nat.lt_succ_of_lt (raw_lt n s))).symm.trans zero,
    (g _ (Nat.lt_succ_of_lt (one_lt n s))).symm.trans one, ?_, ?_⟩
  · intro i e a ha b hb
    have l := Nat.le_of_lt e
    rw [← g _ (slot_bound n l), ← h _ (tag_lt n l false), ← h _ (tag_lt n l true),
      ← g _ (prev_bound l ha.1), ← g _ (prev_bound l hb.1)]
    exact calcBit i e a (h.symm.flag l ha) b (h.symm.flag l hb)
  · intro a ha
    rw [← g _ (Nat.lt_succ_self (outOff n s)), ← g _ (prev_bound (Nat.le_refl s) ha.1)]
    exact readOut a (h.symm.flag (Nat.le_refl _) ha)

variable {M : Nat} {z : Word M} {base row : Nat}

theorem Writes.agree {k : Nat} (h : Writes z base k T) : Agree k (field z base) T := h

theorem Writes.valid (h : Writes z base (tableSize n s) T) :
    Valid z base n s ↔ Design n s T :=
  ⟨h.agree.design, h.agree.symm.design⟩

theorem Writes.eval (h : Writes z base (tableSize n s) T)
    (a : Writes z row (rowSpan n s) v) : Eval z base n s row ↔ Row n s T v :=
  ⟨h.agree.row a.agree, h.agree.symm.row a.agree.symm⟩

theorem Writes.pins (a : Writes z row (rowSpan n s) v) (p : Pin n) :
    Gate.pins z n row p = v (index p) := a _ (input_bound p s)

theorem Writes.output (a : Writes z row (rowSpan n s) v) :
    outputAt z row n s = v (outOff n s) := a _ (Nat.lt_succ_self _)

variable {p : Program (Pin n)}

theorem Presents.complete (h : Presents n s T p) (u : Input (Pin n)) :
    ∃ v, OnPins n v u ∧ Row n s T v ∧ v (outOff n s) = output p u := by
  obtain ⟨v, a, d⟩ := h.1 u
  exact ⟨v, a, d, h.2 u v a d⟩

theorem Presents.sound (h : Presents n s T p) (a : Writes z base (tableSize n s) T)
    (r : Eval z base n s row) (u : Input (Pin n)) (pin : ∀ j, pins z n row j = u j) :
    outputAt z row n s = output p u := by
  have w : Writes z row (rowSpan n s) (field z row) := fun _ _ => rfl
  exact h.2 u (field z row) pin ((a.eval w).mp r)

end PNP.Pure.Tape.TraceBound.Gate

#print axioms PNP.Pure.Tape.TraceBound.Gate.Agree.symm
#print axioms PNP.Pure.Tape.TraceBound.Gate.Agree.flag
#print axioms PNP.Pure.Tape.TraceBound.Gate.Agree.single
#print axioms PNP.Pure.Tape.TraceBound.Gate.Agree.design
#print axioms PNP.Pure.Tape.TraceBound.Gate.Agree.row
#print axioms PNP.Pure.Tape.TraceBound.Gate.Writes.agree
#print axioms PNP.Pure.Tape.TraceBound.Gate.Writes.valid
#print axioms PNP.Pure.Tape.TraceBound.Gate.Writes.eval
#print axioms PNP.Pure.Tape.TraceBound.Gate.Writes.pins
#print axioms PNP.Pure.Tape.TraceBound.Gate.Writes.output
#print axioms PNP.Pure.Tape.TraceBound.Gate.Presents.complete
#print axioms PNP.Pure.Tape.TraceBound.Gate.Presents.sound
