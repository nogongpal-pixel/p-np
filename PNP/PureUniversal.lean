import PNP.PureUniversalCode

/-!
# A single fixed target for both lower-bound questions

The target language is defined before an arbitrary source language
or opponent. None of the equivalences below establishes either
uniform or nonuniform hardness of this target.
-/

namespace PNP.Pure.Tape.Universal

open Window

variable {F G : Family}

def Complete (F : Family) :=
  InNP F ∧ ∀ G, InNP G → (InP F → InP G) ∧ (Small F → Small G)

theorem universal : Complete language := by
  refine ⟨language_np,fun G np => ?_⟩
  obtain ⟨H,_,target,_,_,_,uniform,circuit⟩ := Transfer.transfer np
  obtain ⟨R,d,g,poly,_,code⟩ := linear_code target.1
  exact ⟨fun fast => uniform (code.in_p poly fast),fun small => circuit (code.small poly small)⟩

theorem Complete.equality (u : Complete F) : PeqNP ↔ InP F :=
  ⟨fun eq => (eq F).mpr u.1,fun fast G => ⟨p_subset_np,fun np => (u.2 G np).1 fast⟩⟩

theorem Complete.hard (u : Complete F) : Witness ↔ ¬InP F :=
  ⟨fun w fast => w.elim fun G r => r.2 ((u.2 G r.1).1 fast),fun no => ⟨F,u.1,no⟩⟩

theorem Complete.circuit (u : Complete F) :
    (∃ G, InNP G ∧ ¬Small G) ↔ ¬Small F :=
  ⟨fun w small => w.elim fun G r => r.2 ((u.2 G r.1).2 small),fun no => ⟨F,u.1,no⟩⟩

theorem equality_iff : PeqNP ↔ InP language := universal.equality

theorem separation_iff : ¬PeqNP ↔ ¬InP language :=
  ⟨fun h p => h (equality_iff.mpr p),fun h eq => h (equality_iff.mp eq)⟩

theorem witness_iff : ¬PeqNP ↔ Witness :=
  separation_iff.trans universal.hard.symm

theorem obstruction_iff : ¬PeqNP ↔ Window.Obstruction :=
  witness_iff.trans Transfer.witness_iff_obstruction

theorem linear_iff : ¬PeqNP ↔ Transfer.LinearGap :=
  witness_iff.trans Transfer.linear_iff

theorem circuit_iff : (∃ G, InNP G ∧ ¬Small G) ↔ ¬Small language := universal.circuit

theorem increasing_complete :
    ∃ F, Complete F ∧ Transfer.Target F ∧ Bounds.Resistant F := by
  obtain ⟨F,_,t,_,_,_,fast,size⟩ := Transfer.transfer language_np
  refine ⟨F,⟨Transfer.target_np t,?_⟩,t,Bounds.resistant t.2.2⟩
  intro G np
  exact ⟨fun ok => (universal.2 G np).1 (fast ok),
    fun small => (universal.2 G np).2 (size small)⟩

end PNP.Pure.Tape.Universal

#print axioms PNP.Pure.Tape.Universal.universal
#print axioms PNP.Pure.Tape.Universal.Complete.equality
#print axioms PNP.Pure.Tape.Universal.Complete.hard
#print axioms PNP.Pure.Tape.Universal.Complete.circuit
#print axioms PNP.Pure.Tape.Universal.equality_iff
#print axioms PNP.Pure.Tape.Universal.separation_iff
#print axioms PNP.Pure.Tape.Universal.witness_iff
#print axioms PNP.Pure.Tape.Universal.obstruction_iff
#print axioms PNP.Pure.Tape.Universal.linear_iff
#print axioms PNP.Pure.Tape.Universal.circuit_iff
#print axioms PNP.Pure.Tape.Universal.increasing_complete
