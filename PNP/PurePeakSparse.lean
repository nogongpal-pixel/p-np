import PNP.PurePeakMatched

/-!
# Sparse languages and the order of the exponents

This supplies a consistency check on magnification criteria. A
lower bound against each prescribed polynomial, with a different
sparse language allowed for each bound, is itself implied by the
equality hypothesis.
-/

namespace PNP.Pure.Tape.Peak.Slices

open TraceBound Universal Lift

variable {N n m s t i j k a b p L R I : Nat}
variable {P B q : Nat → Nat} {F V : Family}

def goal (P : Nat → Nat) (N : Nat) := cutAt P N + 1

theorem goal_poly (poly : Poly P) : Poly (goal P) := (cut_poly poly).add (.constant 1)

theorem above (P : Nat → Nat) (N : Nat) : N ≤ goal P N :=
  Nat.le_trans (Nat.le_add_right N 3) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _))

theorem Matched.beats (h : Matched F (goal P)) : Outruns F P := by
  obtain ⟨_,H,high⟩ := h
  refine ⟨H,fun N late c ok => ?_⟩
  obtain ⟨n,_,room,_,hard⟩ := high N late
  have ne : n ≤ N := Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ 2))
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_lt room))
  have lt : cutAt P N < (n+6)*c.size+(n+3) := hard _ ok
  exact Nat.lt_of_not_ge fun small => Nat.not_lt_of_ge
    (Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add_right ne 6) small)
      (Nat.add_le_add_right ne 3)) lt

theorem sparse_powers (eq : PeqNP) :
    ∃ V, InP V ∧ ∀ P, Poly P → ∃ q, Poly q ∧ InP (Steps V q) ∧
      (∀ N, Support (Steps V q) N (extent P N)) ∧ Outruns (Steps V q) P := by
  obtain ⟨V,fast,all⟩ := sparse_of_equality eq
  refine ⟨V,fast,?_⟩
  intro P poly
  obtain ⟨q,len,f,h⟩ := all _ (goal_poly poly) (above P)
  refine ⟨q,len,f,fun N => ?_,h.beats⟩
  exact (h.1 N).more (Nat.le_of_eq (Nat.mul_two (goal P N)).symm)

def Repeatedly (F : Family) (P : Nat → Nat) :=
  ∀ H, ∃ N, H ≤ N ∧ ∃ c : Program (Fin N), c.size ≤ P N ∧ Solves c (F N)

theorem Repeatedly.excludes (lo : Repeatedly F P) (hi : Outruns F P) : False := by
  obtain ⟨H,long⟩ := hi
  obtain ⟨N,late,c,small,ok⟩ := lo H
  exact Nat.not_lt_of_le small (long N late _ ok)

theorem sparse_separates (poly : Poly P)
    (low : ∀ F, InP F → (∀ N, Support F N (extent P N)) → Repeatedly F P) :
    ¬PeqNP := by
  intro eq
  obtain ⟨_,_,all⟩ := sparse_powers eq
  obtain ⟨_,_,fast,few,beats⟩ := all P poly
  exact (low _ fast few).excludes beats

def Saves (F : Family) (B : Nat → Nat) :=
  ∀ H, ∃ N, H ≤ N ∧ ∃ c : Program (Fin N), Solves c (F N) ∧
    ∀ n, Range (B N) (2^n) → (n+6)*c.size+(n+3) < B N

theorem saves_separates (poly : Poly B) (big : ∀ N, N ≤ B N)
    (low : ∀ F, InP F → (∀ N, Support F N (B N+B N)) → Saves F B) :
    ¬PeqNP := by
  intro eq
  obtain ⟨_,_,all⟩ := sparse_of_equality eq
  obtain ⟨_,_,fast,few,H,heavy⟩ := all B poly big
  obtain ⟨N,late,c,ok,cheap⟩ := low _ fast few H
  obtain ⟨n,lim,_,_,large⟩ := heavy N late
  exact Nat.not_lt_of_ge (large c ok) (cheap n lim)

end PNP.Pure.Tape.Peak.Slices

#print axioms PNP.Pure.Tape.Peak.Slices.goal_poly
#print axioms PNP.Pure.Tape.Peak.Slices.above
#print axioms PNP.Pure.Tape.Peak.Slices.Matched.beats
#print axioms PNP.Pure.Tape.Peak.Slices.sparse_powers
#print axioms PNP.Pure.Tape.Peak.Slices.Repeatedly.excludes
#print axioms PNP.Pure.Tape.Peak.Slices.sparse_separates
#print axioms PNP.Pure.Tape.Peak.Slices.saves_separates
