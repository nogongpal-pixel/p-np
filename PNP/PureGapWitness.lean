import PNP.PureClockClosure

/-!
# One fixed NP witness from the finite obstruction

No choice of a permanently surviving roster entry is needed.
The language can package all entries, including clocks on which
some entries are invalid. This theorem does not assert the gap.
-/

namespace PNP.Pure.Tape.Transfer

open Window

variable {r s : Frame} {q : Nat → Nat} {F : Family}

theorem extract (no : NoDomination) : Witness := by
  obtain ⟨r,q,len,hard⟩ := no
  obtain ⟨F,t,back⟩ := test_language r len
  exact ⟨F,target_np t,fun h => hard (back h)⟩

theorem witness_iff_no : Witness ↔ NoDomination :=
  ⟨fun w => finite_to_no_domination (global_to_finite w),extract⟩

theorem witness_iff_finite : Witness ↔ FiniteGap :=
  ⟨global_to_finite,fun h => extract (finite_to_no_domination h)⟩

theorem witness_iff_bits : Witness ↔ BitGap :=
  witness_iff_finite.trans bit_iff.symm

theorem witness_iff_obstruction : Witness ↔ Obstruction :=
  witness_iff_bits.trans obstruction_iff.symm

theorem witness_iff_tail : Witness ↔ Persistent :=
  witness_iff_bits.trans tail_iff.symm

theorem arithmetic_witness (a : Arithmetic) : ∃ F, Target F ∧ ¬InP F :=
  target_witness.mp (witness_iff_bits.mpr (arithmetic_implies a))

theorem pooled_bound (eq : PeqNP) (r : Frame) (len : Poly q) :
    ∃ s, Dominates r q s := by
  obtain ⟨F,h,back⟩ := test_language r len
  exact back ((eq F).mpr (target_np h))

theorem budget_bound (eq : PeqNP) (r : Frame) (len : Poly q) :
    ∃ d, ∀ b, failsAt r q (budget d) b = false := by
  obtain ⟨s,dom⟩ := pooled_bound eq r len
  obtain ⟨d,le⟩ := Window.covered s
  exact ⟨d,(dominates_iff _ _ _).mp fun b F fit => (dom b F fit).weaken le⟩

theorem all_pass (eq : PeqNP) (e k : Nat) :
    ∃ d, ∀ b, trial e k d b = false :=
  budget_bound eq (budget e) (Index.clock_poly k)

def LinearGap :=
  ∃ e, ¬ ∃ d, ∀ b, failsAt (budget e) (fun n => n) (budget d) b = false

theorem missed (np : InNP F) (hard : ¬InP F) {s : Frame} :
    ¬ ∀ b, DFit s b F :=
  fun all => (uniform_iff (verifier_labels np)).mp hard s
    fun fail => fail.elim fun b no => no (all b)

theorem linear_iff : Witness ↔ LinearGap := by
  constructor
  · intro w
    obtain ⟨F,t,hard⟩ := target_witness.mp w
    obtain ⟨r,all⟩ := global_width t.1
    obtain ⟨e,le⟩ := Window.covered r
    refine ⟨e,?_⟩
    rintro ⟨d,easy⟩
    exact missed (target_np t) hard (s := budget d) fun b =>
      (passing_iff _ _ _ _).mp (easy b) F ((all b).weaken Poly.variableN le)
  · rintro ⟨e,gap⟩
    refine extract ⟨budget e,_,Poly.variableN,?_⟩
    rintro ⟨s,dom⟩
    obtain ⟨d,le⟩ := Window.covered s
    exact gap ⟨d,(dominates_iff _ _ _).mp fun b F h => (dom b F h).weaken le⟩

end PNP.Pure.Tape.Transfer

#print axioms PNP.Pure.Tape.Transfer.extract
#print axioms PNP.Pure.Tape.Transfer.witness_iff_no
#print axioms PNP.Pure.Tape.Transfer.witness_iff_finite
#print axioms PNP.Pure.Tape.Transfer.witness_iff_bits
#print axioms PNP.Pure.Tape.Transfer.witness_iff_obstruction
#print axioms PNP.Pure.Tape.Transfer.witness_iff_tail
#print axioms PNP.Pure.Tape.Transfer.arithmetic_witness
#print axioms PNP.Pure.Tape.Transfer.pooled_bound
#print axioms PNP.Pure.Tape.Transfer.budget_bound
#print axioms PNP.Pure.Tape.Transfer.all_pass
#print axioms PNP.Pure.Tape.Transfer.missed
#print axioms PNP.Pure.Tape.Transfer.linear_iff
