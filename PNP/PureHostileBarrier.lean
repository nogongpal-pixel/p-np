import PNP.PureHostileOrder
import PNP.PureHostileBudget
import PNP.PureLiftBridge
import PNP.PureAlternating

/-!
# A distinction between zero inversions and one inversion under projection

The gate bound in SmallProjection is polynomial in input length. Its
witness widths are unrestricted. An equivalent description has exactly
one inversion, a fixed polynomial width Q, and at most 2 Q gates.
These are nonuniform programs and no compilation to a single tape
verifier is claimed. OrderedProjection concerns increasingness in the
certificate only. Excluding it for an NP language is still open.
-/

namespace PNP.Pure.Hostile

open Tape Cycle Balance

variable {n q m s t : Nat} {f : Word n → Prop} {F : Family}

def SmallProjection (F : Family) :=
  ∃ S, Poly S ∧ ∀ n, ∃ q, ∃ p : Program (Fin (n+q)),
    p.size ≤ S n ∧ Checks p (F n)

def SingleProjection (F : Family) :=
  ∃ Q, Poly Q ∧ ∀ n, ∃ p : Program (Fin (n+Q n)),
    p.size ≤ 2 * Q n ∧ p.negs = 1 ∧ Checks (q := Q n) p (F n)

theorem pad_checker (le : q ≤ m) (p : Program (Fin (n+q))) (spec : Checks p f) :
    Checks (q := m) (reindex p (widen (n := n) le)) f :=
  fun x =>
    have eq : ∀ z, output (reindex p (widen (n := n) le)) (append x z) =
        output p (append x (shorten le z)) :=
      fun z => reindex_eval p _ _ _ (agrees le x z)
    (spec x).trans
      ⟨fun yes => yes.elim fun y hy =>
         (padding le y).elim fun z hz => ⟨z, (eq z).trans <|
           (program_respects p (same_append (x := x) (x' := x) (fun _ => rfl) hz.2)).trans hy⟩,
       fun yes => yes.elim fun z hz => ⟨shorten le z, (eq z).symm.trans hz⟩⟩

theorem cap_identity (n s : Nat) : gateCap n s = 2*shortWidth n s :=
  let d := n+(s+1)
  have step : 1+(2*d)+1 = 2+(2*d) := Nat.add_right_comm _ _ _
  have eq : 2*s+(1+2*d)+1 = 2*(s+1)+2*d :=
    (Nat.add_assoc _ _ _).trans <| (add_eq rfl step).trans (Nat.add_assoc _ _ _).symm
  eq.trans (Nat.mul_add _ _ _).symm

theorem wider (n : Nat) (le : s ≤ t) : shortWidth n s ≤ shortWidth n t :=
  Nat.add_le_add (Nat.succ_le_succ le) (Nat.add_le_add_left (Nat.succ_le_succ le) n)

theorem uniform_width (p : Program (Fin (n+q))) (cost : p.size ≤ s) (spec : Checks p f) :
    ∃ r : Program (Fin (n+shortWidth n s)),
      r.size ≤ 2*shortWidth n s ∧ r.negs = 1 ∧ Checks (q := shortWidth n s) r f :=
  (single_checker p spec).elim fun u hu =>
    have le := wider n cost
    let r := widen (n := n) le
    have fit : u.size ≤ 2*shortWidth n s :=
      Nat.le_trans hu.1 <| Nat.le_trans (Nat.le_of_eq (cap_identity _ _))
        (Nat.mul_le_mul_left _ le)
    ⟨reindex u r, Nat.le_trans (Nat.le_of_eq (reindex_size _ _)) fit,
      (reindex_negs _ _).trans hu.2.1, pad_checker le u hu.2.2⟩

theorem single_iff : SingleProjection F ↔ SmallProjection F :=
  ⟨fun h => h.elim fun Q hq =>
     ⟨_, (Poly.constant 2).mul hq.1, fun n => (hq.2 n).elim fun p hp =>
       ⟨Q n, p, hp.1, hp.2.2⟩⟩,
   fun h => h.elim fun S hs =>
     have one := hs.1.add (Poly.constant 1)
     have width : Poly (fun n => shortWidth n (S n)) := one.add (Poly.variableN.add one)
     ⟨_, width, fun n => (hs.2 n).elim fun _ cert =>
       cert.elim fun p hp => uniform_width p hp.1 hp.2⟩⟩

theorem np_projects (np : InNP F) : SmallProjection F :=
  np.elim fun _ hv => hv.elim fun q hq =>
    (p_subset_small hq.1).elim fun _ size =>
      ⟨_, size.1.compose (Poly.variableN.add hq.2.1), fun n =>
        (size.2 (n+q n)).elim fun p hp =>
          ⟨q n, p, hp.1, fun x =>
            (hq.2.2 n x).trans
              ⟨fun yes => yes.elim fun y hy => ⟨y, (hp.2 _).mp hy⟩,
               fun yes => yes.elim fun y hy => ⟨y, (hp.2 _).mpr hy⟩⟩⟩⟩

theorem np_single (np : InNP F) : SingleProjection F :=
  single_iff.mpr (np_projects np)

theorem no_projected_correlation (small : SmallProjection F) :
    ¬Correlates target F :=
  fun good => small.elim fun _ hs => (arbitrary_width hs.1).elim fun m bound =>
    (good m).elim fun n hn => hn.2.elim fun g hg =>
      (hs.2 n).elim fun q programs => programs.elim fun p hp =>
        hg.2 (bound n hn.1 q p (Nat.le_trans hp.1
          (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _))) (F n) g hp.2 hg.1)

theorem nonuniform_exclusion :
    ¬SmallProjection family ∧ ¬SmallProjection (negated family) :=
  ⟨fun small => no_projected_correlation small (one_side (predicts_own target)),
   fun small => no_projected_correlation small (negated_correlates target)⟩

theorem regular_obstruction :
    ∃ T, Regular T ∧ ¬SmallProjection (language T) ∧
      ¬SmallProjection (negated (language T)) ∧
      ∀ F, SmallProjection F → ¬Correlates T F :=
  ⟨target, regular, nonuniform_exclusion.1, nonuniform_exclusion.2,
    fun _ h => no_projected_correlation h⟩

theorem zero_too_weak :
    ∃ F, InP F ∧ InNP F ∧ SingleProjection F ∧ OrderedProjection F ∧ ¬ZeroProjection F :=
  Alternating.counterexample.elim fun G hg =>
    ⟨G, hg.1, hg.2.1, np_single hg.2.1, ordered_iff.mpr (p_subset_small hg.1),
      fun zero => hg.2.2.2 (zero_requires_increasing zero)⟩

def ProjectionGap :=
  ∃ F, InNP F ∧ SingleProjection F ∧ ¬OrderedProjection F

theorem gap_iff : ProjectionGap ↔ NegativeWitness :=
  Iff.trans
    ⟨fun h => h.elim fun G hg =>
       ⟨G, hg.1, fun small => hg.2.2 (ordered_iff.mpr small)⟩,
     fun h => h.elim fun G hg =>
       ⟨G, hg.1, np_single hg.1, fun ordered => hg.2 (ordered_iff.mp ordered)⟩⟩
    Lift.negative_iff_hard.symm

theorem gap_sufficient (h : ProjectionGap) : ¬PeqNP :=
  sufficient (gap_iff.mp h)

end PNP.Pure.Hostile

#print axioms PNP.Pure.Hostile.pad_checker
#print axioms PNP.Pure.Hostile.cap_identity
#print axioms PNP.Pure.Hostile.wider
#print axioms PNP.Pure.Hostile.uniform_width
#print axioms PNP.Pure.Hostile.single_iff
#print axioms PNP.Pure.Hostile.np_projects
#print axioms PNP.Pure.Hostile.np_single
#print axioms PNP.Pure.Hostile.no_projected_correlation
#print axioms PNP.Pure.Hostile.nonuniform_exclusion
#print axioms PNP.Pure.Hostile.regular_obstruction
#print axioms PNP.Pure.Hostile.zero_too_weak
#print axioms PNP.Pure.Hostile.gap_iff
#print axioms PNP.Pure.Hostile.gap_sufficient
