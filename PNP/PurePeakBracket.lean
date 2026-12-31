import PNP.PurePeakStrip

/-!
# Finding a wide enough table at every large input length

Round a polynomial threshold up to the next strictly larger power
of two. Even three times its exponent plus the end marker fits.
-/

namespace PNP.Pure.Tape.Peak.Slices

open TraceBound Universal Lift

variable {N n m s t i j k a b p L R I : Nat}
variable {P : Nat → Nat}

theorem bracket (x : Nat) : ∃ n, x < 2^n ∧ 2^n ≤ (x+1)*2 := by
  induction x with
  | zero => exact ⟨0,Nat.zero_lt_succ 0,Nat.le_succ 1⟩
  | succ x ih =>
    obtain ⟨n,lo,hi⟩ := ih
    rcases Nat.lt_or_eq_of_le (show x+1 ≤ 2^n from lo) with lt | eq
    · exact ⟨n,lt,Nat.le_trans hi (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩
    · refine ⟨n+1,?_,?_⟩
      · exact Nat.lt_of_le_of_lt (Nat.le_of_eq eq) (Count.powers (Nat.lt_succ_self _))
      · exact Nat.le_trans (Nat.le_of_eq (Nat.pow_succ 2 n))
          (Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_of_eq eq.symm) (Nat.le_succ _)))

def cutAt (P : Nat → Nat) (N : Nat) := (N+6)*P N + (N+3)
def extent (P : Nat → Nat) (N : Nat) := (cutAt P N+1)*2
def padded (P : Nat → Nat) (N : Nat) := width N (extent P N)

theorem cut_poly (h : Poly P) : Poly (cutAt P) :=
  ((Poly.variableN.add (.constant 6)).mul h).add (Poly.variableN.add (.constant 3))

theorem extent_poly (h : Poly P) : Poly (extent P) :=
  ((cut_poly h).add (.constant 1)).mul (.constant 2)

theorem padded_poly (h : Poly P) : Poly (padded P) :=
  (Poly.constant 3).mul (Poly.variableN.add (extent_poly h))

theorem triple (n : Nat) : 2^(3*n+3) = (2^n*2^n*2^n)*8 := by
  have expand : 3*n = n+n+n := by
    rw [Nat.succ_mul, Nat.succ_mul, Nat.one_mul]
  have same : 2^(n+n+n)*2^3 = 2^(n+n+n+3) := powers 2 _ _
  rw [expand]
  exact same.symm.trans (congrArg (fun x => x*8)
    ((powers 2 (n+n) n).symm.trans (congrArg (fun x => x*2^n) (powers 2 n n).symm)))

def Suits (P : Nat → Nat) (N n : Nat) :=
  3*n+2 < N ∧ cutAt P N < 2^n ∧ N ≤ width n (2^n) ∧ width n (2^n) ≤ padded P N

theorem suits (h : Poly P) : ∃ a, ∀ N, a ≤ N → ∃ n, Suits P N n := by
  have e := extent_poly h
  obtain ⟨a,grow⟩ := Balance.eventual (((e.mul e).mul e).mul (.constant 8))
  refine ⟨a,fun N late => ?_⟩
  obtain ⟨n,lo,hi⟩ := bracket (cutAt P N)
  have up : 2^(3*n+3) ≤ 2^N := Nat.le_trans (Nat.le_of_eq (triple n))
    (Nat.le_trans (Nat.mul_le_mul_right 8 (Nat.mul_le_mul (Nat.mul_le_mul hi hi) hi))
      (grow N late))
  have enough : 3*n+2 < N := Nat.le_of_not_lt (fun lt => Nat.not_lt_of_ge up (Count.powers lt))
  have len : n ≤ N := Nat.le_trans (Nat.le_mul_of_pos_left n (Nat.zero_lt_succ 2))
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_lt enough))
  have prev : N ≤ cutAt P N :=
    Nat.le_trans (Nat.le_add_right N 3) (Nat.le_add_left _ _)
  exact ⟨n,enough,lo,Nat.le_trans prev (Nat.le_trans (Nat.le_of_lt lo) (width_second _ _)),
    Nat.mul_le_mul_left 3 (Nat.add_le_add len hi)⟩

theorem over {F : Family} (fits : Suits P N n) (sub : Contains F N n)
    {c : Program (Fin N)} (ok : Solves c (F N)) : P N < c.size := by
  have len : n ≤ N := Nat.le_trans (Nat.le_mul_of_pos_left n (Nat.zero_lt_succ 2))
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_lt fits.1))
  exact Nat.lt_of_not_ge fun small => Nat.not_lt_of_ge (Nat.le_trans (cost sub ok)
    (Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add_right len 6) small)
      (Nat.add_le_add_right len 3))) fits.2.1

end PNP.Pure.Tape.Peak.Slices

#print axioms PNP.Pure.Tape.Peak.Slices.bracket
#print axioms PNP.Pure.Tape.Peak.Slices.cut_poly
#print axioms PNP.Pure.Tape.Peak.Slices.extent_poly
#print axioms PNP.Pure.Tape.Peak.Slices.padded_poly
#print axioms PNP.Pure.Tape.Peak.Slices.triple
#print axioms PNP.Pure.Tape.Peak.Slices.suits
#print axioms PNP.Pure.Tape.Peak.Slices.over
