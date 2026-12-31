import PNP.PureExTimeWitness

/-!
# Conditional exponential lower bounds for the fixed tableau question

A single polynomial-time decider for Question suffices for every
sufficiently large fixed divisor. The resulting machine can depend on
the divisor. The assumption InP Question is not established here.
-/

namespace PNP.Pure.Tape.TraceBound

theorem exponential_timed (quick : InP Question) :
    ∃ D H C, 0 < D ∧ ∀ d, D ≤ d → ExTime.TimedCone d H C := by
  obtain ⟨D,H,C,pos,all⟩ := ExTime.machines quick
  refine ⟨D,H,C,pos,?_⟩
  intro d hd
  obtain ⟨U,V,A,h⟩ := all d hd
  exact ExTime.witness h

theorem exponential_tail (quick : InP Question) :
    ∃ D, 0 < D ∧ ∀ d, D ≤ d → Cone (fun n => 2^((n+n)/d)) := by
  obtain ⟨D,_,_,pos,all⟩ := exponential_timed quick
  exact ⟨D,pos,fun d hd => ExTime.forget (all d hd)⟩

theorem exponential (quick : InP Question) :
    ∃ d, 0 < d ∧ Cone (fun n => 2^((n+n)/d)) := by
  obtain ⟨d,pos,all⟩ := exponential_tail quick
  exact ⟨d,pos,all d (Nat.le_refl _)⟩

end PNP.Pure.Tape.TraceBound

#print axioms PNP.Pure.Tape.TraceBound.exponential_timed
#print axioms PNP.Pure.Tape.TraceBound.exponential_tail
#print axioms PNP.Pure.Tape.TraceBound.exponential
