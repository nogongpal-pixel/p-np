import PNP.PureWidthFlat
import PNP.PureWide

/-!
# All polynomial widths with one common verifier budget

The unbounded side uses the same verifier for every width. The
language it presents may depend on that width. The constant side
is unconditional and allows its decider budget to depend on the
constant. No separation assumption is used for the classification.
-/

namespace PNP.Pure.Tape.Width

open Universal Window Roster

variable {F V : Family} {q p : Nat → Nat} {r s : Frame} {e d b c : Nat}

theorem nonconstant (poly : Poly q) : ¬Flat q ↔ Large q :=
  ⟨fun h => (profile poly).elim (fun a => (h a).elim) id,fun l c => separate c l⟩

theorem unbounded (poly : Poly q) : (∀ k, ∃ n, k < q n) ↔ Large q := by
  apply Iff.trans _ (nonconstant poly)
  constructor
  · rintro above ⟨c,all⟩
    obtain ⟨n,high⟩ := above c
    exact (Nat.ne_of_lt high) (all n).symm
  · exact fun h k => ⟨k+1,(nonconstant poly).mp h _⟩

theorem easy_iff (poly : Poly q) : Easy q ↔ Flat q ∨ PeqNP := by
  constructor
  · intro h
    exact (profile poly).elim Or.inl fun l => .inr
      ((Wide.complete poly l).equality.mpr (h _ (Wide.target_width q)))
  · intro h
    exact h.elim flat_easy fun eq F v => (eq F).mpr (at_width_np poly v)

theorem width_hardness (poly : Poly q) :
    (∃ F, AtWidth F q ∧ ¬ InP F) ↔ Large q ∧ ¬PeqNP := by
  constructor
  · rintro ⟨F,v,no⟩
    exact ⟨(nonconstant poly).mp fun small => no (flat_easy small F v),
      fun eq => no ((eq F).mpr (at_width_np poly v))⟩
  · rintro ⟨l,hard⟩
    exact ⟨Wide.target q,Wide.target_width q,fun h => hard ((Wide.complete poly l).equality.mpr h)⟩

theorem circuit_hardness (poly : Poly q) :
    (∃ F, AtWidth F q ∧ ¬ Small F) ↔
      Large q ∧ (∃ F, InNP F ∧ ¬Small F) := by
  constructor
  · rintro ⟨F,v,no⟩
    exact ⟨(nonconstant poly).mp fun small => no (p_subset_small (flat_easy small F v)),
      F,at_width_np poly v,no⟩
  · rintro ⟨l,hard⟩
    exact ⟨Wide.target q,Wide.target_width q,(Wide.complete poly l).circuit.mp hard⟩

theorem same_verifier :
    ∃ r, ∀ q, ∀ b, NFit r q b (Wide.target q) := by
  obtain ⟨Q,Γ,M,t,poly,ok⟩ := Wide.verifier_in_p
  let r : Frame := ⟨M.states.length + M.symbols.length,t,poly⟩
  refine ⟨r,fun q _ => ⟨Q,Γ,M,⟨Nat.le_add_right _ _,Nat.le_add_left _ _⟩,
    fun n _ x => (ok n x).1,?_⟩⟩
  exact fun _ _ _ =>
    ⟨fun yes => yes.elim fun y h => ⟨y,(ok _ _).2.mp h⟩,
     fun yes => yes.elim fun y h => ⟨y,(ok _ _).2.mpr h⟩⟩

theorem threshold_all :
    ∃ c, ∀ e, c ≤ e → ∀ q, Poly q →
      (∀ b, NFit (budget e) q b (Wide.target q)) ∧
      (Fails e q ↔ Large q ∧ ¬PeqNP) := by
  obtain ⟨r,all⟩ := same_verifier
  obtain ⟨c,below⟩ := Window.covered r
  refine ⟨c,fun e hi q poly => ?_⟩
  have fit := fun b => ((all q b).weaken poly below).weaken poly (bigger hi)
  refine ⟨fit,?_,?_⟩
  · intro fails
    have no : ¬Easy q := fun ok => fails (easy_bound ok _)
    exact ⟨(nonconstant poly).mp fun small => no (flat_easy small),
      fun eq => no ((easy_iff poly).mpr (.inr eq))⟩
  · rintro ⟨wide,hard⟩
    exact (complete_gap (Wide.complete poly wide) poly fit).mp hard

theorem all_failures (poly : Poly q) :
    (∃ e, Fails e q) ↔ (∃ F, AtWidth F q ∧ ¬InP F) := by
  refine Iff.trans ?_ (width_hardness poly).symm
  constructor
  · rintro ⟨e,no⟩
    exact ⟨(nonconstant poly).mp fun small => no (easy_bound (flat_easy small) _),
      fun eq => no (Transfer.budget_bound eq _ poly)⟩
  · intro hard
    obtain ⟨c,all⟩ := threshold_all
    exact ⟨c,(all c (Nat.le_refl _) q poly).2.mpr hard⟩

end PNP.Pure.Tape.Width

#print axioms PNP.Pure.Tape.Width.nonconstant
#print axioms PNP.Pure.Tape.Width.unbounded
#print axioms PNP.Pure.Tape.Width.easy_iff
#print axioms PNP.Pure.Tape.Width.width_hardness
#print axioms PNP.Pure.Tape.Width.circuit_hardness
#print axioms PNP.Pure.Tape.Width.same_verifier
#print axioms PNP.Pure.Tape.Width.threshold_all
#print axioms PNP.Pure.Tape.Width.all_failures
