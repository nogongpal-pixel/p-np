import PNP.PureGateTable

/-! Existence of a complete evaluation row for every pin assignment. -/

namespace PNP.Pure.Tape.TraceBound.Gate

def put (v : Bits) (i : Nat) (a : Bool) : Bits := fun j => if j = i then a else v j

theorem put_here (v : Bits) (i : Nat) (a : Bool) : put v i a i = a := ite_eq_left rfl

theorem put_before (v : Bits) {i j : Nat} (a : Bool) (h : j < i) : put v i a j = v j :=
  ite_eq_right (Nat.ne_of_lt h)

variable {n s : Nat} {P : Plan} {v : Bits} {u : Input (Pin n)}

def sources (u : Input (Pin n)) (a b : Nat) :=
  if h : a < 6 then
    if g : b < n+1 then u (⟨a, h⟩, ⟨b, g⟩) else false
  else false

theorem sources_get (u : Input (Pin n)) (p : Pin n) :
    sources u p.1.val p.2.val = u p := by
  unfold sources
  rw [dite_eq_left p.1.isLt, dite_eq_left p.2.isLt]

def seed (u : Input (Pin n)) : Bits := flatten (sources u) (n+1) 6

theorem seed_pins (u : Input (Pin n)) : OnPins n (seed u) u :=
  fun p => (flatten_get _ p.1.isLt p.2.isLt).trans (sources_get u p)

theorem OnPins.put {i : Nat} (h : OnPins n v u) (a : Bool) (e : raw n ≤ i) :
    OnPins n (Gate.put v i a) u :=
  fun p => (put_before v a (Nat.lt_of_lt_of_le (index_lt p) e)).trans (h p)

def Prepared (n s : Nat) (P : Plan) (u : Input (Pin n)) (v : Bits) :=
  OnPins n v u ∧ v (raw n) = false ∧ v (raw n+1) = true ∧
  ∀ i, i < s → v (slot n i) = (P i).run v

theorem Prepared.start (P : Plan) (u : Input (Pin n)) :
    ∃ v, Prepared n 0 P u v := by
  let x := put (seed u) (raw n) false
  refine ⟨put x (raw n+1) true,
    ((seed_pins u).put false (Nat.le_refl _)).put true (Nat.le_succ _), ?_,
    put_here _ _ _, fun _ e => (Nat.not_lt_zero _ e).elim⟩
  exact (put_before x true (Nat.lt_succ_self _)).trans (put_here _ _ _)

theorem Prepared.keep (r : Prepared n s P u v) (h : Fits n s P) (a : Bool) :
    Prepared n s P u (put v (slot n s) a) := by
  refine ⟨r.1.put a (Nat.le_of_lt (raw_lt n s)),
    (put_before v a (raw_lt n s)).trans r.2.1,
    (put_before v a (one_lt n s)).trans r.2.2.1, ?_⟩
  intro i e
  have t := slot_lt n e
  obtain ⟨x, y⟩ := h i (Nat.le_of_lt e)
  unfold Ins.run
  rw [put_before v a t, put_before v a (Nat.lt_trans x t), put_before v a (Nat.lt_trans y t)]
  exact r.2.2.2 i e

theorem Prepared.next (r : Prepared n s P u v) (h : Fits n s P) :
    Prepared n (s+1) P u (put v (slot n s) ((P s).run v)) := by
  have w := r.keep h ((P s).run v)
  refine ⟨w.1, w.2.1, w.2.2.1, ?_⟩
  intro i e
  cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ e) with
  | inl a => exact w.2.2.2 i a
  | inr a =>
    obtain ⟨x, y⟩ := h s (Nat.le_refl _)
    rw [a, put_here]
    unfold Ins.run
    rw [put_before v _ x, put_before v _ y]

theorem Fits.prepared (h : Fits n s P) (u : Input (Pin n)) : ∃ v, Prepared n s P u v := by
  induction s with
  | zero => exact Prepared.start P u
  | succ s ih =>
    have d : Fits n s P := fun i e => h i (Nat.le_succ_of_le e)
    obtain ⟨v, a⟩ := ih d
    exact ⟨_, a.next d⟩

theorem Fits.values (h : Fits n s P) (u : Input (Pin n)) :
    ∃ v, OnPins n v u ∧ Values n s P v := by
  obtain ⟨v, a⟩ := h.prepared u
  have w := a.keep h (v (P s).x)
  refine ⟨_, w.1, w.2.1, w.2.2.1, w.2.2.2, ?_⟩
  rw [put_here, put_before v _ (h s (Nat.le_refl _)).1]

theorem Stamped.rows {T : Bits} (h : Stamped n s T P) (u : Input (Pin n)) :
    ∃ v, OnPins n v u ∧ Row n s T v := by
  obtain ⟨v, a, b⟩ := h.fits.values u
  exact ⟨v, a, h.row b⟩

end PNP.Pure.Tape.TraceBound.Gate

#print axioms PNP.Pure.Tape.TraceBound.Gate.put_here
#print axioms PNP.Pure.Tape.TraceBound.Gate.put_before
#print axioms PNP.Pure.Tape.TraceBound.Gate.sources_get
#print axioms PNP.Pure.Tape.TraceBound.Gate.seed_pins
#print axioms PNP.Pure.Tape.TraceBound.Gate.OnPins.put
#print axioms PNP.Pure.Tape.TraceBound.Gate.Prepared.start
#print axioms PNP.Pure.Tape.TraceBound.Gate.Prepared.keep
#print axioms PNP.Pure.Tape.TraceBound.Gate.Prepared.next
#print axioms PNP.Pure.Tape.TraceBound.Gate.Fits.prepared
#print axioms PNP.Pure.Tape.TraceBound.Gate.Fits.values
#print axioms PNP.Pure.Tape.TraceBound.Gate.Stamped.rows
