import PNP.PurePeakCount
import PNP.PureProduct

/-!
# An explicit lower bound with an adjustable bit budget

Taking n = b+k allows for an address length of b+1 bits when
n+2 and the program size are both at most 2^b. A program already
larger than that needs no encoding in this case.
-/

namespace PNP.Pure.Tape.Peak.Count

open TraceBound Lift

variable {n m d k i j a b : Nat}

variable {F : Family} {p : Program (Fin n)}


theorem adjustable (top : Hardest F n) (ok : Solves p (F n)) (bits : n ≤ b+k)
    (terminals : n+2 ≤ 2^b) (scale : 2^k ≤ b+5) :
    2^n ≤ (b+5)*p.size+(b+2) := by
  rcases Nat.le_total p.size (2^b) with small | large
  · have room : n+2+p.size ≤ 2^(b+1) := by
      rw [Nat.pow_succ,Nat.mul_two]
      exact Nat.add_le_add terminals small
    exact lower top ok room
  · have step := Nat.pow_le_pow_right (Nat.zero_lt_succ 1) bits
    have eq : 2^k*2^b = 2^(b+k) :=
      (PNP.Pure.powers 2 k b).trans (congrArg (fun z => 2^z) (Nat.add_comm _ _))
    exact Nat.le_trans step (Nat.le_trans (Nat.le_of_eq eq.symm)
      (Nat.le_trans (Nat.mul_le_mul scale large) (Nat.le_add_right _ _)))

theorem basic : ∀ j, j+2 ≤ 2^(j+1)
  | 0 => Nat.le_refl _
  | j+1 => Nat.le_trans (Nat.succ_le_succ (basic j)) (powers (Nat.lt_succ_self _))

theorem strict (top : Hardest F n) (ok : Solves p (F n)) :
    2^n ≤ (n+6)*p.size+(n+3) :=
  adjustable (b := n+1) (k := 0) top ok (Nat.le_succ _) (basic n) (Nat.succ_le_succ (Nat.zero_le _))

def coefficient (n : Nat) := n+6+(n+3)

theorem grows (top : ∀ n, Hardest F n) {P : Nat → Nat} (poly : Poly P) :
    ∃ H, ∀ n, H ≤ n → ∀ p : Program (Fin n), Solves p (F n) → P n < p.size := by
  have aux : Poly (fun n => (n+6)*P n+(n+3)+1) :=
    (((Poly.variableN.add (.constant 6)).mul poly).add
      (Poly.variableN.add (.constant 3))).add (.constant 1)
  obtain ⟨H,later⟩ := Balance.eventual aux
  refine ⟨H,?_⟩
  intro m hm q ok
  apply Nat.lt_of_not_ge
  intro short
  have cut := Nat.le_trans (strict (top m) ok) (Nat.add_le_add_right (Nat.mul_le_mul_left (m+6) short) _)
  exact Nat.lt_irrefl (2^m) (Nat.lt_of_le_of_lt cut (later m hm))

theorem slope (top : ∀ n, Hardest F n) (r : Nat) :
    ∃ H, ∀ n, H ≤ n → ∀ p : Program (Fin n), Solves p (F n) → (2^n)^r < p.size^(r+1) := by
  have pc : Poly coefficient := (Poly.variableN.add (.constant 6)).add (Poly.variableN.add (.constant 3))
  obtain ⟨H,large⟩ := grows top (pc.power r)
  refine ⟨H,?_⟩
  intro m hm q ok
  have high := large m hm q ok
  have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) high
  have ub : 2^m ≤ q.size * coefficient m := by
    unfold coefficient
    rw [Nat.mul_add,Nat.mul_comm q.size (m+6)]
    exact Nat.le_trans (strict (top m) ok) (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ pos) _)
  rw [Nat.pow_succ]
  exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_left ub r)
    (Nat.lt_of_le_of_lt (Nat.le_of_eq (Vote.prod_power _ _ _))
      (Nat.mul_lt_mul_of_pos_left high (Nat.pow_pos pos)))

theorem exponential_of_top (top : ∀ n, Hardest F n) : Exponential F := by
  obtain ⟨H,all⟩ := slope top 1
  refine ⟨2,H,Nat.zero_lt_succ 1,?_⟩
  intro m hm q ok
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.one_mul (2^m)).symm) (all m hm q ok)

theorem exponential_maximal : Exponential maximal := exponential_of_top hardest

theorem unconditional : Exponential maximal ∧ ¬Small maximal ∧ ¬InP maximal :=
  ⟨exponential_maximal,exponential_maximal.not_small,
    fun easy => exponential_maximal.not_small (p_subset_small easy)⟩

theorem assertion (eq : PeqNP) : AssertionA :=
  ⟨maximal,maximal_in_e eq,exponential_maximal⟩

end PNP.Pure.Tape.Peak.Count

#print axioms PNP.Pure.Tape.Peak.Count.adjustable
#print axioms PNP.Pure.Tape.Peak.Count.basic
#print axioms PNP.Pure.Tape.Peak.Count.strict
#print axioms PNP.Pure.Tape.Peak.Count.grows
#print axioms PNP.Pure.Tape.Peak.Count.slope
#print axioms PNP.Pure.Tape.Peak.Count.exponential_of_top
#print axioms PNP.Pure.Tape.Peak.Count.exponential_maximal
#print axioms PNP.Pure.Tape.Peak.Count.unconditional
#print axioms PNP.Pure.Tape.Peak.Count.assertion
