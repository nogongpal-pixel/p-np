import PNP.PurePadRounds

/-!
# Counting complete groups of a fixed positive length

The quotient is ordinary natural-number division. The proof follows
its fuel recursion, so no choice of a quotient function is needed.
-/

namespace PNP.Pure.Tape.Pad.ExPad

variable {d n m q r : Nat}

theorem cancel_tail (n : Nat) : ∀ k, n+k-k = n
  | 0 => rfl
  | k+1 => (Nat.succ_sub_succ _ _).trans (cancel_tail n k)

theorem advance_count (eq : n = d*q+r) (full : r+1 = d) :
    n+1 = d*(q+1)+0 :=
  (congrArg Nat.succ eq).trans (congrArg (fun k => d*q+k) full)

theorem div_fuel (hd : 0 < d) (hr : r < d) (eq : n = d*q+r)
    (room : n < m) : Nat.div.go d hd m n room = q := by
  induction q generalizing n m with
  | zero =>
    cases m with
    | zero => exact (Nat.not_lt_zero _ room).elim
    | succ m =>
      have small : n < d := Nat.lt_of_le_of_lt (Nat.le_of_eq (eq.trans (Nat.zero_add _))) hr
      rw [Nat.div.go.eq_1,dite_eq_right (Nat.not_le_of_lt small)]
  | succ q ih =>
    cases m with
    | zero => exact (Nat.not_lt_zero _ room).elim
    | succ m =>
      have split : n = d*q+r+d := eq.trans (Nat.add_right_comm (d*q) d r)
      have le : d ≤ n := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq split.symm)
      have rest : n-d = d*q+r :=
        (congrArg (fun k => k-d) split).trans (cancel_tail _ _)
      rw [Nat.div.go.eq_1,dite_eq_left le]
      exact congrArg Nat.succ (ih rest _)

theorem div_count (hr : r < d) (eq : n = d*q+r) : n / d = q := by
  have hd := Nat.lt_of_le_of_lt (Nat.zero_le _) hr
  change Nat.div n d = q
  rw [Nat.div.eq_1,dite_eq_left hd]
  exact div_fuel hd hr eq _

theorem count_parts (hd : 0 < d) (n : Nat) :
    ∃ q r, r < d ∧ n = d*q+r := by
  induction n with
  | zero => exact ⟨0,0,hd,rfl⟩
  | succ n ih =>
    obtain ⟨q,r,hr,eq⟩ := ih
    rcases Nat.lt_or_eq_of_le hr with lt | full
    · exact ⟨q,r+1,lt,congrArg Nat.succ eq⟩
    · exact ⟨q+1,0,hd,advance_count eq full⟩

theorem div_parts (hd : 0 < d) (n : Nat) :
    ∃ r, r < d ∧ n = d*(n/d)+r := by
  obtain ⟨q,r,hr,eq⟩ := count_parts hd n
  exact ⟨r,hr,eq.trans (congrArg (fun k => d*k+r) (div_count hr eq).symm)⟩

theorem div_bounds (hd : 0 < d) (n : Nat) : d*(n/d) ≤ n ∧ n < d*(n/d+1) := by
  obtain ⟨r,hr,eq⟩ := div_parts hd n
  exact ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq eq.symm),
    Nat.lt_of_le_of_lt (Nat.le_of_eq eq) (Nat.add_lt_add_left hr _)⟩

theorem div_le (hd : 0 < d) (n : Nat) : n/d ≤ n :=
  Nat.le_trans (Nat.le_mul_of_pos_left _ hd) (div_bounds hd n).1

theorem div_iff (hd : 0 < d) : q ≤ n/d ↔ d*q ≤ n :=
  ⟨fun le => Nat.le_trans (Nat.mul_le_mul_left _ le) (div_bounds hd n).1,
    fun le => Nat.le_of_not_lt fun lt => Nat.not_lt_of_ge
      (Nat.le_trans (Nat.mul_le_mul_left _ lt) le) (div_bounds hd n).2⟩

theorem div_mono (hd : 0 < d) (le : n ≤ m) : n/d ≤ m/d :=
  (div_iff hd).mpr (Nat.le_trans (div_bounds hd _).1 le)

end PNP.Pure.Tape.Pad.ExPad

#print axioms PNP.Pure.Tape.Pad.ExPad.cancel_tail
#print axioms PNP.Pure.Tape.Pad.ExPad.advance_count
#print axioms PNP.Pure.Tape.Pad.ExPad.div_fuel
#print axioms PNP.Pure.Tape.Pad.ExPad.div_count
#print axioms PNP.Pure.Tape.Pad.ExPad.count_parts
#print axioms PNP.Pure.Tape.Pad.ExPad.div_parts
#print axioms PNP.Pure.Tape.Pad.ExPad.div_bounds
#print axioms PNP.Pure.Tape.Pad.ExPad.div_le
#print axioms PNP.Pure.Tape.Pad.ExPad.div_iff
#print axioms PNP.Pure.Tape.Pad.ExPad.div_mono
