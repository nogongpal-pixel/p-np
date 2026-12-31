import PNP.PureGateBounds

/-!
# Finite evidence for topological instructions

A plan assigns a concrete pair of source indices and operation tags to
every live instruction. Extracting it requires only finitely many choices.
A plan specifies the source and tags of the copy instruction as well.
-/

namespace PNP.Pure.Tape.TraceBound.Gate

structure Ins where
  x : Nat
  y : Nat
  gate : Bool
  op : Bool

abbrev Plan := Nat → Ins

def Ins.src (u : Ins) (b : Bool) := if b then u.y else u.x

def Ins.code (u : Ins) (b : Bool) := if b then u.op else u.gate

def Ins.run (u : Ins) (v : Bits) := logic u.gate u.op (v u.x) (v u.y)

def FitsAt (n i : Nat) (u : Ins) := u.x < slot n i ∧ u.y < slot n i

def Fits (n s : Nat) (P : Plan) := ∀ i, i ≤ s → FitsAt n i (P i)

def Stamped (n s : Nat) (T : Bits) (P : Plan) :=
  ∀ i, i ≤ s → ∀ b, Single n s T i b ((P i).src b) ∧ T (tag n s i b) = (P i).code b

def Steps (n s : Nat) (P : Plan) (v : Bits) :=
  (∀ i, i < s → v (slot n i) = (P i).run v) ∧ v (slot n s) = v (P s).x

def Values (n s : Nat) (P : Plan) (v : Bits) :=
  v (raw n) = false ∧ v (raw n+1) = true ∧ Steps n s P v

theorem finite_select {U : Type} {A : Nat → U → Prop} (d : U) (k : Nat)
    (h : ∀ i, i < k → ∃ u, A i u) : ∃ f : Nat → U, ∀ i, i < k → A i (f i) := by
  induction k with
  | zero => exact ⟨fun _ => d, fun _ g => (Nat.not_lt_zero _ g).elim⟩
  | succ k ih =>
    obtain ⟨f, a⟩ := ih (fun i g => h i (Nat.lt_succ_of_lt g))
    obtain ⟨u, g⟩ := h k (Nat.lt_succ_self k)
    refine ⟨fun i => if i = k then u else f i, ?_⟩
    intro i e
    change A i (if i = k then u else f i)
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ e) with
    | inl t =>
      rw [ite_eq_right (Nat.ne_of_lt t)]
      exact a i t
    | inr t =>
      rw [t, ite_eq_left rfl]
      exact g

variable {n s i : Nat} {T v : Bits} {P : Plan}

theorem Design.stamped (h : Design n s T) : ∃ P, Stamped n s T P := by
  let A := fun i (u : Ins) => ∀ b, Single n s T i b (u.src b) ∧ T (tag n s i b) = u.code b
  have each : ∀ i, i < s+1 → ∃ u, A i u := by
    intro i e
    obtain ⟨⟨x, a⟩, ⟨y, b⟩⟩ := h i (Nat.le_of_lt_succ e)
    refine ⟨⟨x, y, T (tag n s i false), T (tag n s i true)⟩, ?_⟩
    intro bit
    cases bit with
    | false => exact ⟨a, rfl⟩
    | true => exact ⟨b, rfl⟩
  obtain ⟨P, g⟩ := finite_select ⟨0, 0, false, false⟩ (s+1) each
  exact ⟨P, fun i le => g i (Nat.lt_succ_of_le le)⟩

theorem Stamped.design (h : Stamped n s T P) : Design n s T :=
  fun i e => ⟨⟨_, (h i e false).1⟩, ⟨_, (h i e true).1⟩⟩

theorem Stamped.fits (h : Stamped n s T P) : Fits n s P :=
  fun i e => ⟨(h i e false).1.1.1, (h i e true).1.1.1⟩

theorem Stamped.values (h : Stamped n s T P) (r : Row n s T v) : Values n s P v := by
  refine ⟨r.1, r.2.1, ?_, r.2.2.2 _ (h s (Nat.le_refl s) false).1.1⟩
  intro i e
  obtain ⟨a, g⟩ := h i (Nat.le_of_lt e) false
  obtain ⟨b, o⟩ := h i (Nat.le_of_lt e) true
  have step := r.2.2.1 i e _ a.1 _ b.1
  rw [g, o] at step
  exact step

theorem Stamped.row (h : Stamped n s T P) (r : Values n s P v) : Row n s T v := by
  refine ⟨r.1, r.2.1, ?_, ?_⟩
  · intro i e x hx y hy
    obtain ⟨a, g⟩ := h i (Nat.le_of_lt e) false
    obtain ⟨b, o⟩ := h i (Nat.le_of_lt e) true
    rw [a.2 x hx, b.2 y hy, g, o]
    exact r.2.2.1 i e
  · intro x hx
    rw [(h s (Nat.le_refl s) false).1.2 x hx]
    exact r.2.2.2

theorem FitsAt.bound {u : Ins} (h : FitsAt n i u) (b : Bool) :
    u.src b < slot n i := by
  cases b with
  | false => exact h.1
  | true => exact h.2

end PNP.Pure.Tape.TraceBound.Gate

#print axioms PNP.Pure.Tape.TraceBound.Gate.finite_select
#print axioms PNP.Pure.Tape.TraceBound.Gate.Design.stamped
#print axioms PNP.Pure.Tape.TraceBound.Gate.Stamped.design
#print axioms PNP.Pure.Tape.TraceBound.Gate.Stamped.fits
#print axioms PNP.Pure.Tape.TraceBound.Gate.Stamped.values
#print axioms PNP.Pure.Tape.TraceBound.Gate.Stamped.row
#print axioms PNP.Pure.Tape.TraceBound.Gate.FitsAt.bound
