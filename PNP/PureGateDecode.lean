import PNP.PureGateWire

/-!
# From records to shared circuits

Surjectivity of the labels recovers the named input of every recorded
operation. All s instructions, including unused ones, may be retained.
The terminal copy is represented by the free output constructor.
-/

namespace PNP.Pure.Tape.TraceBound.Gate

variable {W : Type} {n s i j : Nat} {r : W → Nat} {P : Plan}

def Reach (k : Nat) (r : W → Nat) := ∀ j, j < k → ∃ w, r w = j

theorem Reach.bind {k : Nat} (h : Reach k r) : Reach (k+1) (bindWire r k) := by
  intro j e
  cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ e) with
  | inl a =>
    obtain ⟨w, b⟩ := h j a
    exact ⟨some w, b⟩
  | inr a => exact ⟨none, a.symm⟩

theorem rect_cell {w k : Nat} (e : j < k*w) :
    ∃ a, a < k ∧ ∃ b, b < w ∧ a*w+b = j := by
  induction k with
  | zero =>
    rw [Nat.zero_mul] at e
    exact (Nat.not_lt_zero _ e).elim
  | succ k ih =>
    cases Nat.lt_or_ge j (k*w) with
    | inl h =>
      obtain ⟨a, ha, b, hb, f⟩ := ih h
      exact ⟨a, Nat.lt_succ_of_lt ha, b, hb, f⟩
    | inr h =>
      obtain ⟨b, g⟩ := difference h
      rw [g, Nat.succ_mul] at e
      exact ⟨k, Nat.lt_succ_self _, b, Nat.lt_of_add_lt_add_left e, g.symm⟩

theorem index_reach (n : Nat) : Reach (raw n) (index (n := n)) := by
  intro j e
  obtain ⟨a, ha, b, hb, f⟩ := rect_cell (k := 6) (w := n+1) e
  exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), f⟩

def wrap (g o : Bool) (a b : W) (q : Program (Option W)) : Program W :=
  if g then .gate (if o then .either else .both) a b q else .inv a q

theorem wrap_size (g o : Bool) (a b : W) (q : Program (Option W)) :
    (wrap g o a b q).size = q.size + 1 := by
  cases g <;> rfl

theorem Reads.wrap (g o : Bool) (a b : W) (q : Program (Option W))
    (h : Reads n s i P r (fun x => output q (extend x (logic g o (x a) (x b))))) :
    Reads n s i P r (output (Gate.wrap g o a b q)) := by
  cases g <;> cases o <;> exact h

theorem read_program (h : Fits n s P) (d : Nat) (e : i+d = s) (rdy : Reach (slot n i) r) :
    ∃ p : Program W, p.size = d ∧ Reads n s i P r (output p) := by
  induction d generalizing W i with
  | zero =>
    have eq : i = s := e
    obtain ⟨w, a⟩ := rdy (P s).x (by rw [eq]; exact (h s (Nat.le_refl _)).1)
    refine ⟨.output w, rfl, ?_⟩
    intro v x t lab
    rw [t.2.2.2, ← a]
    exact lab w
  | succ d ih =>
    have next : (i+1) + d = s := by rw [Nat.succ_add]; exact e
    have pos : i < s := Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_right (Nat.zero_lt_succ d)) e
    obtain ⟨x, y⟩ := h i (Nat.le_of_lt pos)
    obtain ⟨a, ha⟩ := rdy (P i).x x
    obtain ⟨b, hb⟩ := rdy (P i).y y
    have ext : Reach (slot n (i+1)) (bindWire r (slot n i)) := rdy.bind
    obtain ⟨q, len, tail⟩ := ih next ext
    refine ⟨wrap (P i).gate (P i).op a b q,
      (wrap_size _ _ _ _ _).trans (congrArg Nat.succ len),
      Reads.wrap _ _ _ _ q (tail.advance pos ?_)⟩
    intro v u lab
    unfold Ins.run
    rw [← ha, ← hb, lab a, lab b]

theorem program_exact {T : Bits} (h : Design n s T) :
    ∃ p : Program (Pin n), p.size = s ∧ Presents n s T p := by
  obtain ⟨P, a⟩ := h.stamped
  have reach : Reach (slot n 0)
      (bindWire (bindWire (index (n := n)) (constWire n false)) (constWire n true)) :=
    (index_reach n).bind.bind
  obtain ⟨q, len, read⟩ := read_program a.fits s (Nat.zero_add s) reach
  exact ⟨.const false (.const true q), len,
    a.presents (Reads.constant false (Reads.constant true read))⟩

theorem program_of_design {T : Bits} (h : Design n s T) :
    ∃ p : Program (Pin n), p.size ≤ s ∧ Presents n s T p := by
  obtain ⟨p, len, a⟩ := program_exact h
  exact ⟨p, Nat.le_of_eq len, a⟩

end PNP.Pure.Tape.TraceBound.Gate

#print axioms PNP.Pure.Tape.TraceBound.Gate.Reach.bind
#print axioms PNP.Pure.Tape.TraceBound.Gate.rect_cell
#print axioms PNP.Pure.Tape.TraceBound.Gate.index_reach
#print axioms PNP.Pure.Tape.TraceBound.Gate.wrap_size
#print axioms PNP.Pure.Tape.TraceBound.Gate.Reads.wrap
#print axioms PNP.Pure.Tape.TraceBound.Gate.read_program
#print axioms PNP.Pure.Tape.TraceBound.Gate.program_exact
#print axioms PNP.Pure.Tape.TraceBound.Gate.program_of_design
