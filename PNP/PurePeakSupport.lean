import PNP.PurePeakLimit

/-!
# Exact support control at each length

A list of representatives covers all positive words. The cover is
empty if the cutoff is zero.
-/

namespace PNP.Pure.Tape.Peak.Slices

open TraceBound Universal Lift

variable {N n m s t i j k a b p L R I : Nat}
variable {F : Family} {Q Γ : Type} {M : Machine Q Γ} {T : Nat → Nat}

def Support (F : Family) (N s : Nat) :=
  ∃ l : List (Word N), l.length ≤ s ∧ ∀ x : Word N, F N x → ∃ v ∈ l, Same v x

theorem bracket_strict (x : Nat) : ∃ n, Range (x+1) (2^n) := by
  induction x with
  | zero => exact ⟨0,Nat.le_refl _,Nat.not_succ_le_self _⟩
  | succ x ih =>
    obtain ⟨n,lo,hi⟩ := ih
    rcases Nat.lt_or_eq_of_le lo with lt | eq
    · exact ⟨n,lt,fun h => hi (Nat.le_trans (Nat.add_le_add (Nat.le_succ _) (Nat.le_succ _)) h)⟩
    · refine ⟨n+1,?_,?_⟩
      · exact Nat.lt_of_le_of_lt (Nat.le_of_eq eq) (Count.powers (Nat.lt_succ_self _))
      · rw [Nat.pow_succ,Nat.mul_two,←eq]
        exact Nat.not_le_of_lt (Nat.add_lt_add (Nat.lt_succ_self _) (Nat.lt_succ_self _))

theorem Range.le (h : Range b (2^n)) (f : Range b (2^m)) : n ≤ m := by
  apply Nat.le_of_not_lt
  intro lt
  have step : 2^(m+1) ≤ 2^n := Nat.pow_le_pow_right (Nat.zero_lt_succ 1) lt
  rw [Nat.pow_succ,Nat.mul_two] at step
  exact h.2 (Nat.le_trans (Nat.add_le_add f.1 f.1) step)

theorem Range.unique (h : Range b (2^n)) (f : Range b (2^m)) : n = m :=
  Nat.le_antisymm (h.le f) (f.le h)

theorem level_support {q : Nat → Nat} (eq : q N = scale N b k)
    (h : Range b (2^n)) : Support (Steps (saving M T) q) N (2^n) := by
  refine ⟨(words n).map (strip N),?_,?_⟩
  · exact Nat.le_of_eq ((mapped_length _ _).trans (word_count n))
  intro x yes
  unfold Steps at yes
  rw [eq] at yes
  obtain ⟨_,_,good⟩ := yes
  obtain ⟨a,lim,thin⟩ := only_thin good
  have same := lim.unique h
  subst a
  obtain ⟨v,mem,agree⟩ := thin.represent
  exact ⟨_,mapped_mem (strip N) mem,agree⟩

theorem Support.more (h : Support F N a) (le : a ≤ b) : Support F N b :=
  h.elim fun l p => ⟨l,Nat.le_trans p.1 le,p.2⟩

theorem uniform_support {q : Nat → Nat} (eq : q N = scale N b k) :
    Support (Steps (saving M T) q) N (b+b) := by
  cases b with
  | zero =>
    refine ⟨[],Nat.le_refl _,fun _ yes => ?_⟩
    unfold Steps at yes
    rw [eq] at yes
    obtain ⟨_,_,good⟩ := yes
    obtain ⟨_,lim,_⟩ := only_thin good
    exact (lim.2 (Nat.zero_le _)).elim
  | succ b =>
    obtain ⟨_,lim⟩ := bracket_strict b
    exact (level_support eq lim).more (Nat.le_of_lt (Nat.lt_of_not_ge lim.2))

end PNP.Pure.Tape.Peak.Slices

#print axioms PNP.Pure.Tape.Peak.Slices.bracket_strict
#print axioms PNP.Pure.Tape.Peak.Slices.Range.le
#print axioms PNP.Pure.Tape.Peak.Slices.Range.unique
#print axioms PNP.Pure.Tape.Peak.Slices.level_support
#print axioms PNP.Pure.Tape.Peak.Slices.Support.more
#print axioms PNP.Pure.Tape.Peak.Slices.uniform_support
