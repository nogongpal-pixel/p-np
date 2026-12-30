import PNP.PureGlue

/-!
# Two-way statements, retaining their constructive quantifiers

Hard lengths use actual length witnesses. Negating Small gives a separate
equivalence with the absence of a single polynomial obstruction. These
conclusions do not invoke an inference from double negation to existence.
-/

namespace PNP.Pure.Cycle

open Tape

def Escapes (F : Family) :=
  ∀ S, Poly S → ∀ m, ∃ n, m ≤ n ∧
    ∀ p : Program (Fin n), p.size ≤ S n → ¬Solves p (F n)

def Repeated (F : Family) :=
  ∀ S K, Poly S → Poly K → ∀ m, ∃ n, m ≤ n ∧ PairAt (S n) (K n + 1) (F n)

variable {F : Family}

theorem many_pairs (mono : ∀ n, Increasing (F n)) (labels : ∀ n, Labelled (F n))
    (hard : Escapes F) : Repeated F :=
  fun S K test turns m =>
    (hard _ (poly_budget test (turns.add (.constant 1))) m).elim fun n witness =>
      ⟨n, witness.1, (combine (mono n) (labels n) (S n) (Nat.zero_lt_succ (K n))).elim
        (fun small => small.elim fun p hp => False.elim (witness.2 p hp.1 hp.2)) id⟩

theorem positive_length (n : Nat) : n < (n+1)*(0+1) :=
  Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) (Nat.mul_one _).symm

theorem repeated_long (h : Repeated F) : Long F :=
  ⟨0, fun exponent m =>
    (h _ _ (Poly.variableN.power exponent) Poly.variableN m).elim fun n found =>
      ⟨n, found.1, long_at found.2 (positive_length n)⟩⟩

theorem long_iff (mono : ∀ n, Increasing (F n)) (labels : ∀ n, Labelled (F n)) :
    Long F ↔ Escapes F :=
  ⟨fun h _ poly => hard_lengths mono h poly, fun h => repeated_long (many_pairs mono labels h)⟩

theorem pairs_iff (mono : ∀ n, Increasing (F n)) (labels : ∀ n, Labelled (F n)) :
    Repeated F ↔ Long F :=
  ⟨repeated_long, fun h => many_pairs mono labels ((long_iff mono labels).mp h)⟩

theorem path_iff :
    PathWitness ↔ ∃ F, InNP F ∧ (∀ n, Increasing (F n)) ∧ Escapes F :=
  ⟨fun h => h.elim fun F p =>
    ⟨F, p.1, p.2.1, (long_iff p.2.1 (verifier_labels p.1)).mp p.2.2⟩,
   fun h => h.elim fun F p =>
    ⟨F, p.1, p.2.1, (long_iff p.2.1 (verifier_labels p.1)).mpr p.2.2⟩⟩

/-- A polynomial budget excluding even a cycle of n+1 drops at each length. -/
def Blocks (F : Family) :=
  ∃ S, Poly S ∧ ∀ n, ¬PairAt (S n) (n+1) (F n)

theorem blocks_iff (mono : ∀ n, Increasing (F n)) (labels : ∀ n, Labelled (F n)) :
    Small F ↔ Blocks F := by
  constructor
  · intro h
    obtain ⟨S, poly, all⟩ := h
    refine ⟨_, poly.probe 0, ?_⟩
    intro n pair
    obtain ⟨p, cost, sol⟩ := all n
    exact finite_exclusion (mono n) (long_at pair (positive_length n))
      (Nat.le_refl _) p cost sol
  · intro h
    obtain ⟨S, poly, no⟩ := h
    refine ⟨_, poly_budget poly (Poly.variableN.add (.constant 1)), ?_⟩
    intro n
    exact (combine (mono n) (labels n) (S n) (Nat.zero_lt_succ n)).elim id
      (fun yes => False.elim (no n yes))

theorem no_small_iff (mono : ∀ n, Increasing (F n)) (labels : ∀ n, Labelled (F n)) :
    ¬Small F ↔ ∀ S, Poly S → ¬¬∃ n, PairAt (S n) (n+1) (F n) :=
  ⟨fun hard S poly absent => hard ((blocks_iff mono labels).mpr
    ⟨S, poly, fun n pair => absent ⟨n, pair⟩⟩),
   fun claim small => ((blocks_iff mono labels).mp small).elim fun S h =>
    claim S h.1 (fun some => some.elim h.2)⟩

def NoBlocker (F : Family) :=
  ∀ S K, Poly S → Poly K → ∀ m, ¬¬∃ n, m ≤ n ∧ PairAt (S n) (K n + 1) (F n)

theorem relax_pair {n s t k : Nat} {f : Word n → Prop} (h : PairAt s k f) (le : t ≤ s) :
    PairAt t k f := by
  obtain ⟨i, B, C, e, a, b, same, pos, neg, there, back, err⟩ := h
  exact ⟨i, B, C, e, a, b, same, pos, neg,
    fun g fit => there g (fit.weaken le), fun g fit => back g (fit.weaken le), err⟩

theorem all_points {n s k : Nat} {f : Word n → Prop} (mono : Increasing f)
    (labels : Labelled f) (h : PairAt s (k+1) f) : s < (n+1)*2^n := by
  obtain ⟨b, lab⟩ := labels
  obtain ⟨_, B, C, e, _, _, _, good, bad, there, _, err⟩ := h
  have le : e ≤ (k+1+(k+1))*e :=
    Nat.le_trans (Nat.le_add_left e ((k+1+k)*e)) (Nat.le_of_eq (Nat.succ_mul _ _).symm)
  have diff := Cone.broad mono there good bad (Nat.lt_of_le_of_lt le err)
  let P := pick b (words n)
  have pos : Cone.Yes f P := fun x mem => (lab x).mpr (picked mem).2
  have cover : Cone.PosCover P B := by
    intro x hx
    obtain ⟨y, mem, eq⟩ := representatives x
    have yes := (respect mono lab eq).trans ((lab x).mp (good x hx))
    exact ⟨y, include_point mem yes, sub_of_same eq⟩
  exact Nat.lt_of_lt_of_le (diff.1 P pos cover)
    (Nat.mul_le_mul_left (n+1) (Nat.le_trans (compact _ _) (Nat.le_of_eq (word_count n))))

theorem no_blocker_iff (mono : ∀ n, Increasing (F n)) (labels : ∀ n, Labelled (F n)) :
    ¬Small F ↔ NoBlocker F := by
  constructor
  · intro hard S K tests turns m absent
    let c := (m+1)*2^m
    let T := fun n => S n + c
    have blocked : ∀ n, ¬PairAt (T n) (K n+1) (F n) := by
      intro n pair
      rcases Nat.lt_or_ge n m with below | ge
      · have low := Nat.le_of_lt below
        have short : (n+1)*2^n ≤ c :=
          Nat.mul_le_mul (Nat.succ_le_succ low) (Nat.pow_le_pow_right (Nat.zero_lt_succ _) low)
        exact Nat.not_le_of_lt (all_points (mono n) (labels n) pair)
          (Nat.le_trans short (Nat.le_add_left _ _))
      · exact absent ⟨n, ge, relax_pair pair (Nat.le_add_right _ _)⟩
    apply hard
    refine ⟨_, poly_budget (tests.add (.constant c)) (turns.add (.constant 1)), ?_⟩
    intro n
    exact (combine (mono n) (labels n) (T n) (Nat.zero_lt_succ (K n))).elim id
      (fun yes => False.elim (blocked n yes))
  · intro claim
    apply (no_small_iff mono labels).mpr
    intro S poly no
    exact claim S _ poly Poly.variableN 0 fun h => h.elim fun n hx => no ⟨n, hx.2⟩

def NegativeWitness :=
  ∃ F : Family, InNP F ∧ (∀ n, Increasing (F n)) ∧ NoBlocker F

theorem negative_iff :
    NegativeWitness ↔ ∃ F, InNP F ∧ (∀ n, Increasing (F n)) ∧ ¬Small F :=
  ⟨fun h => h.elim fun F p =>
    ⟨F, p.1, p.2.1, (no_blocker_iff p.2.1 (verifier_labels p.1)).mpr p.2.2⟩,
   fun h => h.elim fun F p =>
    ⟨F, p.1, p.2.1, (no_blocker_iff p.2.1 (verifier_labels p.1)).mp p.2.2⟩⟩

theorem sufficient (h : NegativeWitness) : ¬ PeqNP :=
  fun eq => (negative_iff.mp h).elim fun F hf =>
    hf.2.2 (p_subset_small ((eq F).mpr hf.1))

theorem negative_of_path (h : PathWitness) : NegativeWitness :=
  h.elim fun F hf => negative_iff.mpr
    ⟨F, hf.1, hf.2.1, no_polynomial_family hf.2.1 hf.2.2⟩

end PNP.Pure.Cycle

#print axioms PNP.Pure.Cycle.many_pairs
#print axioms PNP.Pure.Cycle.long_iff
#print axioms PNP.Pure.Cycle.pairs_iff
#print axioms PNP.Pure.Cycle.path_iff
#print axioms PNP.Pure.Cycle.blocks_iff
#print axioms PNP.Pure.Cycle.no_small_iff
#print axioms PNP.Pure.Cycle.all_points
#print axioms PNP.Pure.Cycle.no_blocker_iff
#print axioms PNP.Pure.Cycle.negative_iff
#print axioms PNP.Pure.Cycle.sufficient
#print axioms PNP.Pure.Cycle.negative_of_path
