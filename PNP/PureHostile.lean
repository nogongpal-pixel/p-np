import PNP.PureHostileAccuracy

/-!
# Monotonicity and strong circuit hardness do not force NP correlation

The original and the projected constructions satisfy the same hypothesis
below. The projected one defeats all NP labels in both directions.
This does not decide whether the original construction has an NP
predictor and does not separate P from NP.
-/

namespace PNP.Pure.Hostile

open Tape Balance Cycle

variable {F : Family} {T : Labelling}

def Hard (T : Labelling) :=
  ∀ S, Poly S → ∃ m, ∀ n, m ≤ n → ∀ p : Program (Fin n),
    p.size ≤ turns n*S n → Narrow (T n) (output p)

def Regular (T : Labelling) :=
  (∀ n, Increasing (language T n)) ∧ Long (language T) ∧ Repeated (language T) ∧
  Escapes (language T) ∧ ¬Small (language T) ∧
  (∃ m, ∀ n, m ≤ n → PairAt (budget n) (turns n) (language T n)) ∧ Hard T

def PredictsAt (T : Labelling) (F : Family) :=
  ∀ m, ∃ n, m ≤ n ∧ ∃ g : Word n → Bool, (∀ x, F n x ↔ g x = true) ∧
    (turns n+1)*(layer n).length ≤ rate n*agreement (T n) g

def Correlates (T : Labelling) (F : Family) :=
  ∀ m, ∃ n, m ≤ n ∧ ∃ g : Word n → Bool, (∀ x, F n x ↔ g x = true) ∧ ¬Narrow (T n) g

theorem original_threshold (F : Family) :
    PredictsAt Balance.target F ↔ Balance.Predicts F := Iff.rfl

theorem original_regular : Regular Balance.target :=
  ⟨Balance.increasing, Balance.long, Balance.repeated, Balance.escapes, Balance.large,
    ready.elim fun m all =>
      ⟨m, fun n ge => finite_pair (optimal (all n ge).2).2⟩,
    fun _ size => Balance.exponential size⟩

theorem strong : Hard target :=
  fun _ size => (projected (Poly.constant 0) size).elim fun m bound =>
    ⟨m, fun n ge p cost =>
      bound n ge 0 (Nat.zero_le _) p cost (fun x => output p x = true) (output p)
        (no_witness (fun _ => Iff.rfl)) (fun _ => Iff.rfl)⟩

theorem regular : Regular target :=
  ⟨monotonicity, traces, cycles, hard_lengths, not_small,
    ready.elim fun m all => ⟨m, fun n ge => repeated_pair (all n ge)⟩, strong⟩

theorem one_side (good : PredictsAt T F) : Correlates T F :=
  fun m => (good m).elim fun n hn => hn.2.elim fun g hg =>
    ⟨n, hn.1, g, hg.1, fun narrow => Nat.not_le_of_lt narrow.2 hg.2⟩

theorem predicts_own (T : Labelling) : PredictsAt T (language T) :=
  fun m =>
    have bound : turns m+1 ≤ rate m :=
      Nat.add_le_add_left (Nat.zero_lt_succ (height m)) (turns m)
    ⟨m, Nat.le_refl _, T m, fun _ => Iff.rfl,
      Nat.le_trans (Nat.mul_le_mul_right _ bound)
        (Nat.le_of_eq (congrArg (rate m * ·) (diagonal (T m)).symm))⟩

theorem no_correlation (h : InNP F) : ¬Correlates target F :=
  fun good => (np_accuracy h).elim fun m bounded =>
    (good m).elim fun n hn => hn.2.elim fun g hg => hg.2 (bounded n hn.1 g hg.1)

theorem no_predictor (h : InNP F) : ¬PredictsAt target F :=
  fun good => no_correlation h (one_side good)

theorem not_np : ¬InNP family :=
  fun h => no_predictor h (predicts_own target)

theorem counterexample :
    ∃ T, Regular T ∧ ¬InNP (language T) ∧
      ∀ F, InNP F → ¬Correlates T F :=
  ⟨target, regular, not_np, fun _ h => no_correlation h⟩

theorem insufficient :
    ¬(∀ T, Regular T → ∃ F, InNP F ∧ PredictsAt T F) :=
  fun rule => (rule target regular).elim fun _ h => no_predictor h.1 h.2

theorem correlation_lower (hard : Hard T) (corr : Correlates T F)
    {S : Nat → Nat} (size : Poly S) (start : Nat) :
    ∃ n, start ≤ n ∧ ∀ p : Program (Fin n), p.size ≤ turns n*S n → ¬Solves p (F n) :=
  (hard S size).elim fun m all =>
    (corr (m+start)).elim fun n hn => hn.2.elim fun g hg =>
      ⟨n, Nat.le_trans (Nat.le_add_left _ _) hn.1, fun p cost sol =>
        have eq : ∀ x, g x = output p x :=
          fun x => bool_agree ((hg.1 x).symm.trans (sol x))
        have same : agreement (T n) g = agreement (T n) (output p) :=
          Vote.hits_eq (fun x =>
            congrArg (fun b => if T n x then b else !b) (eq x)) _
        have near := all n (Nat.le_trans (Nat.le_add_right _ _) hn.1) p cost
        have scaled := congrArg (rate n * ·) same
        hg.2 ⟨Nat.lt_of_lt_of_eq near.1 scaled.symm, Nat.lt_of_le_of_lt (Nat.le_of_eq scaled) near.2⟩⟩

theorem correlation_suffices (hard : Hard T) (h : InNP F) (corr : Correlates T F) :
    ¬PeqNP :=
  fun eq => (p_subset_small ((eq F).mpr h)).elim fun _ hs =>
    (correlation_lower hard corr hs.1 0).elim fun n hn =>
      (hs.2 n).elim fun p hp =>
        hn.2 p (Nat.le_trans hp.1 (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _))) hp.2

theorem original_two_sided (h : InNP F) (corr : Correlates Balance.target F) :
    ¬PeqNP :=
  correlation_suffices (fun _ size => Balance.exponential size) h corr

end PNP.Pure.Hostile

#print axioms PNP.Pure.Hostile.original_threshold
#print axioms PNP.Pure.Hostile.original_regular
#print axioms PNP.Pure.Hostile.strong
#print axioms PNP.Pure.Hostile.regular
#print axioms PNP.Pure.Hostile.one_side
#print axioms PNP.Pure.Hostile.predicts_own
#print axioms PNP.Pure.Hostile.no_correlation
#print axioms PNP.Pure.Hostile.no_predictor
#print axioms PNP.Pure.Hostile.not_np
#print axioms PNP.Pure.Hostile.counterexample
#print axioms PNP.Pure.Hostile.insufficient
#print axioms PNP.Pure.Hostile.correlation_lower
#print axioms PNP.Pure.Hostile.correlation_suffices
#print axioms PNP.Pure.Hostile.original_two_sided
