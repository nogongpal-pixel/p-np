import PNP.PureCostGet

/-!
# A consistent finite family of rows

The selected program is shared across all assignments. Each row
comes from the completeness of its evaluation equations. The finitely
many existential witnesses are collected by induction on their count.
-/

namespace PNP.Pure.Tape.Peak.Cert

open TraceBound Universal Lift

variable {n s t : Nat} {v : Bits}

def Rows (n t s : Nat) (v T : Bits) (rows : Nat → Bits) :=
  ∀ i, i < t → ∃ x : Word n, value x = i ∧
    Gate.OnPins n (rows i) (fan x) ∧ Gate.Row n s T (rows i) ∧
    rows i (Gate.outOff n s) = v i

theorem collect {P : Nat → Bits → Prop} (t : Nat) (h : ∀ i, i < t → ∃ w, P i w) :
    ∃ rows : Nat → Bits, ∀ i, i < t → P i (rows i) := by
  induction t with
  | zero => exact ⟨fun _ _ => false, fun i lt => (Nat.not_lt_zero i lt).elim⟩
  | succ t ih =>
    obtain ⟨prev, holds⟩ := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    obtain ⟨w, good⟩ := h t (Nat.lt_succ_self t)
    refine ⟨fun i => if i = t then w else prev i, ?_⟩
    intro i lt
    change P i (if i = t then w else prev i)
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with
    | inl old =>
      rw [ite_eq_right (Nat.ne_of_lt old)]
      exact holds i old
    | inr eq =>
      subst i
      rw [ite_eq_left rfl]
      exact good

theorem rows_exist (big : t = 2^n) (fits : Fits n v s) :
    ∃ T rows, Gate.Design n s T ∧ Rows n t s v T rows := by
  obtain ⟨p, len, all⟩ := fits_pins.mp fits
  obtain ⟨T, design, table⟩ := Gate.design_of_program p len
  have one : ∀ i, i < t → ∃ w : Bits, ∃ x : Word n, value x = i ∧
      Gate.OnPins n w (fan x) ∧ Gate.Row n s T w ∧ w (Gate.outOff n s) = v i := by
    intro i hi
    let x : Word n := fun j => dig i j.val
    have atIndex : value x = i := Binary.value_dig n i (Nat.lt_of_lt_of_eq hi big)
    obtain ⟨w, pins, eval, out⟩ := table.complete (fan x)
    exact ⟨w, x, atIndex, pins, eval, out.trans ((all x).trans (congrArg v atIndex))⟩
  obtain ⟨rows, each⟩ := collect t one
  exact ⟨T, rows, design, each⟩

end PNP.Pure.Tape.Peak.Cert

#print axioms PNP.Pure.Tape.Peak.Cert.collect
#print axioms PNP.Pure.Tape.Peak.Cert.rows_exist
