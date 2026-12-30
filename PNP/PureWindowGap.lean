import PNP.PureWindowPool

/-!
# Finite windows, with the language chosen last

The verifier frame and witness polynomial must remain fixed. A new
verifier, decider and labeling may be chosen on each window. Even
with that freedom a proved gap suffices for a uniform separation.
No successful gap is asserted.
-/

namespace PNP.Pure.Tape.Window

open PNP.Pure.Tape.Index

def Witness := ∃ F, InNP F ∧ ¬InP F

def Challenge (r : Frame) (q : Nat → Nat) (s : Frame) :=
  ∃ b F, NFit r q b F ∧ ¬DFit s b F

def FiniteGap :=
  ∃ r q, Poly q ∧ ∀ s, ¬ ¬ Challenge r q s

def NoDomination :=
  ∃ r q, Poly q ∧ ¬ ∃ s, Dominates r q s

theorem no_witness_iff : NoWitness ↔ ¬Witness :=
  ⟨fun no w => w.elim fun F h => no F h.1 h.2,fun no F np hard => no ⟨F,np,hard⟩⟩

theorem global_to_finite (w : Witness) : FiniteGap := by
  obtain ⟨F,np,hard⟩ := w
  obtain ⟨r,q,len,all⟩ := global_n np
  refine ⟨r,q,len,?_⟩
  intro s no
  exact (uniform_iff (verifier_labels np)).mp hard s
    fun block => block.elim fun b h => no ⟨b,F,all b,h⟩

theorem finite_to_no_domination (gap : FiniteGap) : NoDomination := by
  obtain ⟨r,q,len,all⟩ := gap
  refine ⟨r,q,len,?_⟩
  intro win
  obtain ⟨s,dom⟩ := win
  exact all s fun lose => lose.elim fun b pre => pre.elim fun F h => h.2 (dom b F h.1)

theorem obstruction_to_witness (gap : NoDomination) : ¬ ¬ Witness :=
  fun no => gap.elim fun r h => h.elim fun _ hq =>
    uniform_pool (no_witness_iff.mpr no) r hq.1 hq.2

theorem separation (gap : NoDomination) : ¬PeqNP :=
  fun eq => gap.elim fun r h => h.elim fun _ hq => under_equality eq r hq.1 hq.2

theorem separation_of_windows (gap : FiniteGap) : ¬PeqNP :=
  separation (finite_to_no_domination gap)

theorem finite_iff : (¬ ¬ Witness) ↔ ¬ ¬ FiniteGap :=
  ⟨fun w no => w fun h => no (global_to_finite h),
   fun gap no => gap fun h => obstruction_to_witness (finite_to_no_domination h) no⟩

theorem domination_iff :
    NoWitness ↔ ∀ r q, Poly q → ¬ ¬ ∃ s, Dominates r q s :=
  ⟨fun h r _ len => uniform_pool h r len,fun all => no_witness_iff.mpr fun w =>
    (finite_to_no_domination (global_to_finite w)).elim fun r hr =>
      hr.elim fun q hq => all r q hq.1 hq.2⟩

end PNP.Pure.Tape.Window

#print axioms PNP.Pure.Tape.Window.no_witness_iff
#print axioms PNP.Pure.Tape.Window.global_to_finite
#print axioms PNP.Pure.Tape.Window.finite_to_no_domination
#print axioms PNP.Pure.Tape.Window.obstruction_to_witness
#print axioms PNP.Pure.Tape.Window.separation
#print axioms PNP.Pure.Tape.Window.separation_of_windows
#print axioms PNP.Pure.Tape.Window.finite_iff
#print axioms PNP.Pure.Tape.Window.domination_iff
