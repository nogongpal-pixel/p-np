import PNP.PureTraceExponential

/-!
# An inclusive high-bit disjunction

For a field of n+1 bits, keep the low r bits and OR all bits from
r through n into one final bit. If n = r+k, this costs exactly k OR
gates for each selected field.
-/

namespace PNP.Pure.Tape.TraceBound.Sharp

variable {n r k t j : Nat}

def readBit (d : Fin 6) (j : Nat) (x : Input (Pin n)) :=
  Lift.stream (fun i : Fin (n+1) => x (d,i)) j

def high (r : Nat) (d : Fin 6) : Nat → Input (Pin n) → Bool
  | 0,x => readBit d r x
  | k+1,x => high r d k x || readBit d (r+k+1) x

theorem bit_ok (d : Fin 6) (x : Input (Pin n)) (hj : j ≤ n) :
    readBit d j x = x (d,⟨j,Nat.lt_succ_of_le hj⟩) :=
  Lift.in_word _ (Nat.lt_succ_of_le hj)

theorem bit_run (n : Nat) (d : Fin 6) (j : Nat) :
    Run (raw n) (readBit d j) 0 := by
  if low : j ≤ n then
    exact (Run.pin (raw n) (d,⟨j,Nat.lt_succ_of_le low⟩)).agree
      (fun x => (bit_ok d x low).symm)
  else
    exact (Run.lit _ false).agree (fun x =>
      (outside (fun i : Fin (n+1) => x (d,i)) j
        (fun lt => low (Nat.le_of_lt_succ lt))).symm)

theorem high_run (n r : Nat) (d : Fin 6) (k : Nat) :
    Run (raw n) (high r d k) k := by
  induction k with
  | zero => exact bit_run n d r
  | succ k ih => exact Run.gate .either ih (bit_run n d _)

theorem high_iff (d : Fin 6) (x : Input (Pin n)) :
    high r d k x = true ↔ ∃ j, r ≤ j ∧ j ≤ r+k ∧ readBit d j x = true := by
  induction k with
  | zero =>
    constructor
    · intro h
      exact ⟨r,Nat.le_refl _,Nat.le_refl _,h⟩
    · rintro ⟨j,a,b,h⟩
      have eq : j = r := Nat.le_antisymm b a
      subst j
      exact h
  | succ k ih =>
    constructor
    · intro h
      cases (or_bit _ _).mpr h with
      | inl earlier =>
        obtain ⟨j,lo,hi,yes⟩ := ih.mp earlier
        exact ⟨j,lo,Nat.le_succ_of_le hi,yes⟩
      | inr last => exact ⟨_,Nat.le_add_right r (k+1),Nat.le_refl _,last⟩
    · rintro ⟨j,lo,hi,yes⟩
      apply (or_bit _ _).mp
      cases Nat.lt_or_eq_of_le hi with
      | inl before => exact .inl (ih.mpr ⟨j,lo,Nat.le_of_lt_succ before,yes⟩)
      | inr eq => exact .inr (eq ▸ yes)

theorem high_off (d : Fin 6) (x : Input (Pin n)) (width : r+k = n)
    (digits : ∀ j : Fin (n+1), x (d,j) = dig t j.val) (low : t ≤ top r) :
    high r d k x = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨j,lo,hi,yes⟩ := (high_iff _ _).mp hit
  have valid := Nat.le_trans hi (Nat.le_of_eq width)
  exact Bool.false_ne_true (((bit_ok _ _ valid).trans ((digits _).trans
    (beyond (top_iff.mp low) lo))).symm.trans yes)

theorem high_on (d : Fin 6) (x : Input (Pin n)) (width : r+k = n)
    (digits : ∀ j : Fin (n+1), x (d,j) = dig t j.val)
    (room : t ≤ top (n+1)) (large : ¬t ≤ top r) :
    high r d k x = true := by
  cases eq : high r d k x with
  | true => rfl
  | false =>
    exfalso
    apply large
    apply top_iff.mpr
    apply all_low (top_iff.mp room)
    intro j inside fromR
    apply Bool.eq_false_iff.mpr
    intro yes
    have valid := Nat.le_of_lt_succ inside
    apply Bool.eq_false_iff.mp eq
    exact (high_iff d x).mpr ⟨j,fromR,Nat.le_trans valid (Nat.le_of_eq width.symm),
      (bit_ok d x valid).trans ((digits _).trans yes)⟩

end PNP.Pure.Tape.TraceBound.Sharp

#print axioms PNP.Pure.Tape.TraceBound.Sharp.bit_ok
#print axioms PNP.Pure.Tape.TraceBound.Sharp.bit_run
#print axioms PNP.Pure.Tape.TraceBound.Sharp.high_run
#print axioms PNP.Pure.Tape.TraceBound.Sharp.high_iff
#print axioms PNP.Pure.Tape.TraceBound.Sharp.high_off
#print axioms PNP.Pure.Tape.TraceBound.Sharp.high_on
