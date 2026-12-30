import PNP.PureArityIntervals
import PNP.PureAritySharp

/-!
# Exact certificate widths for one inversion on the alternating language

At length 2m, a verifier with one inversion and q certificate bits exists
exactly when m ≤ 2^q. The same characterization holds for the number
of supporting bits when the total certificate width is unrestricted.
Taking m = 2^q attains the exponential bound for every q on a fixed
language in P. No optimality of the cone circuit's size is asserted.
-/

namespace PNP.Pure.Arity

open Tape Hostile Alternating

variable {m q r : Nat}

theorem alternating_cones (enough : m ≤ 2^q) :
    ∃ p : Program (Fin (m+m+q)), p.size = coneSize (m+m) m q ∧ p.negs = 1 ∧
      Checks p (Alternating.language (m+m)) :=
  (cone_program (m+m) enough).elim fun p hp =>
    ⟨p, hp.1, hp.2.1, fun x => (at_odd x).trans (hp.2.2 x)⟩

theorem width_exact (m q : Nat) :
    (∃ p : Program (Fin (m+m+q)), p.negs = 1 ∧ Checks p (Alternating.language (m+m))) ↔
      m ≤ 2^q :=
  ⟨fun yes => yes.elim fun _ h =>
     single_width h.2 h.1 (drops_prefix (Nat.le_refl (m+m))),
   fun enough => (alternating_cones enough).elim fun p hp => ⟨p,hp.2⟩⟩

theorem support_exact (m r : Nat) :
    (∃ q, ∃ p : Program (Fin (m+m+q)), ∃ Y : List (Fin q),
       p.negs = 1 ∧ Checks p (Alternating.language (m+m)) ∧
       WitnessSupport (m+m) q p Y ∧ Y.length ≤ r) ↔ m ≤ 2^r :=
  ⟨fun yes => yes.elim fun _ h => h.elim fun _ hp => hp.elim fun _ hy =>
     Nat.le_trans (single_bound hy.2.1 hy.1 hy.2.2.1 (drops_prefix (Nat.le_refl _)))
       (Nat.pow_le_pow_right (Nat.zero_lt_succ _) hy.2.2.2),
   fun enough => ((width_exact m r).mpr enough).elim fun p hp =>
     ⟨r, p, positions r, hp.1, hp.2, all_certificates _ _ _, Nat.le_of_eq (positions_length r)⟩⟩

theorem exponent_order (le : 2^q ≤ 2^r) : q ≤ r :=
  Nat.le_of_not_lt fun below =>
    have limit := Nat.le_trans (Nat.pow_le_pow_right (Nat.zero_lt_succ _) below) le
    have strict : 2^r < 2^(r+1) :=
      Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_right (Nat.pow_pos (Nat.zero_lt_succ _)))
        (Nat.mul_two _).symm
    Nat.not_le_of_lt strict limit

theorem optimal_support {s : Nat} {p : Program (Fin (2^q+2^q+s))} {Y : List (Fin s)}
    (single : p.negs = 1) (spec : Checks p (Alternating.language (2^q+2^q)))
    (keep : WitnessSupport (2^q+2^q) s p Y) : q ≤ Y.length :=
  exponent_order ((support_exact _ _).mp ⟨s,p,Y,single,spec,keep,Nat.le_refl _⟩)

theorem deterministic_cost (p : Program (Fin (2^q+2^q)))
    (sol : Solves p (Alternating.language (2^q+2^q))) : q+1 ≤ p.negs :=
  have strict := ordinary_bound sol (drops_prefix (Nat.le_refl _))
  Nat.lt_of_not_ge fun bad => Nat.not_le_of_lt strict
    (Nat.pow_le_pow_right (Nat.zero_lt_succ _) bad)

theorem projected_cost {s : Nat} {p : Program (Fin (2^q+2^q+s))}
    (single : p.negs = 1) (spec : Checks p (Alternating.language (2^q+2^q)))
    (positive : 1 ≤ q) : 2^q+2^q+q+1 ≤ p.size :=
  have excess : 2^p.negs ≤ 2^q :=
    Nat.pow_le_pow_right (Nat.zero_lt_succ _) (Nat.le_trans (Nat.le_of_eq single) positive)
  strict_gate_bound spec (all_bits _) (drops_prefix (Nat.le_refl _)) excess (Nat.le_refl _)

theorem every_width (q : Nat) :
    ∃ p : Program (Fin (2^q+2^q+q)), p.size = coneSize (2^q+2^q) (2^q) q ∧
      p.negs = 1 ∧ Checks p (Alternating.language (2^q+2^q)) ∧
      Drops (Alternating.language (2^q+2^q)) (path (2^q+2^q)) (2^q) ∧
      (∀ k x, Drops (Alternating.language (2^q+2^q)) x k → k ≤ 2^q) ∧
      (∀ Y, WitnessSupport (2^q+2^q) q p Y → q ≤ Y.length) ∧
      (∀ r : Program (Fin (2^q+2^q)), Solves r (Alternating.language (2^q+2^q)) →
        q+1 ≤ r.negs) :=
  (alternating_cones (Nat.le_refl (2^q))).elim fun p hp =>
    ⟨p, hp.1, hp.2.1, hp.2.2, drops_prefix (Nat.le_refl _),
      fun _ _ => single_width hp.2.2 hp.2.1, fun _ => optimal_support hp.2.1 hp.2.2,
      deterministic_cost⟩

end PNP.Pure.Arity

#print axioms PNP.Pure.Arity.alternating_cones
#print axioms PNP.Pure.Arity.width_exact
#print axioms PNP.Pure.Arity.support_exact
#print axioms PNP.Pure.Arity.exponent_order
#print axioms PNP.Pure.Arity.optimal_support
#print axioms PNP.Pure.Arity.deterministic_cost
#print axioms PNP.Pure.Arity.projected_cost
#print axioms PNP.Pure.Arity.every_width
