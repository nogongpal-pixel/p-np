import PNP.PureMaxObstructionRoster

/-!
# Finite-window forms of the one-loss hypothesis

Only C and B are unbounded parameters in Tested. These equivalences
do not establish that the finite tests succeed at unbounded caps.
The double negations in the unwitnessed form are retained.
-/

namespace PNP.Pure.Tape.Peak.Obstruction

open TraceBound Roster

variable {C D B : Nat} {F : Family} {e : Entry}

theorem time_mono (le : C ≤ D) (n : Nat) : time C n ≤ time D n :=
  Nat.pow_le_pow_right (Nat.zero_lt_succ 1) (Nat.add_le_add (Nat.mul_le_mul_right _ le) le)

theorem tested_down (h : Tested D B) (le : C ≤ D) : Tested C B := by
  intro e mem
  obtain ⟨states,symbols⟩ := sound mem
  obtain ⟨a,amem,same⟩ := complete e.machine (Nat.le_trans states le) (Nat.le_trans symbols le)
  obtain ⟨n,inside,large,bad⟩ := h a amem
  refine ⟨n,inside,Nat.lt_of_le_of_lt le large,?_⟩
  rcases halt_cases e.machine n (time C n) with out | stop
  · exact .inl out
  · refine .inr ((missing_iff _).mpr (loss_of_fault a.machine ?_ bad))
    intro x
    obtain ⟨run,read⟩ := resume e.machine x (stop x) (time_mono le n)
    have agree := same n x (time D n)
    exact ⟨agree.1.trans run,bit_congr (agree.2.trans read).symm⟩

theorem observation (C : Nat) (e : Entry) :
    ∃ F, InE F ∧ ∃ b, C ≤ b ∧ ∀ n, b < n → Loss F n → Hit C e := by
  obtain ⟨H,extend⟩ := uniform_extension
  obtain ⟨G,easy,run⟩ := extend C C e.machine
  have ge := Nat.le_add_left C H
  exact ⟨G,easy,H+C,ge,fun n lt small => ⟨n,Nat.lt_of_le_of_lt ge lt,
    fault_of_loss e.machine (run n (Nat.le_of_lt lt)) small⟩⟩

theorem tests_of_one (h : OneLoss) (C : Nat) : ∃ B, Tested C B := by
  apply collect
  intro e _
  obtain ⟨G,easy,b,_,hit⟩ := observation C e
  obtain ⟨n,lt,small⟩ := one_iff_late.mp h G easy b
  exact hit n lt small

theorem at_decider (h : e.machine.Decides (time C) F) (bad : Hit C e) :
    ∃ n, C < n ∧ Loss F n := by
  obtain ⟨n,lt,fail⟩ := bad
  exact ⟨n,lt,loss_of_fault e.machine (h n) fail⟩

theorem hit_of_test (h : Tested C B) (mem : e ∈ entries C) : Hit C e := by
  obtain ⟨n,_,bad⟩ := h e mem
  exact ⟨n,bad⟩

theorem one_iff_tested : OneLoss ↔ ∀ C, ∃ B, Tested C B := by
  refine ⟨tests_of_one,?_⟩
  intro tests F easy
  obtain ⟨C,_,e,mem,ok⟩ := represent easy 0
  obtain ⟨B,test⟩ := tests C
  obtain ⟨n,_,small⟩ := at_decider ok (hit_of_test test mem)
  exact ⟨n,small⟩

theorem one_iff_unbounded : OneLoss ↔ ∀ b, ∃ C B, b ≤ C ∧ Tested C B := by
  refine one_iff_tested.trans ⟨?_,?_⟩
  · intro tests b
    obtain ⟨B,ok⟩ := tests b
    exact ⟨b,B,Nat.le_refl _,ok⟩
  · intro tests b
    obtain ⟨C,B,le,ok⟩ := tests b
    exact ⟨B,tested_down ok le⟩

theorem fixed_iff :
    Everywhere ↔ ∃ C, ∃ e ∈ entries C, ¬Hit C e := by
  constructor
  · rintro ⟨F,easy,all⟩
    obtain ⟨C,_,e,mem,ok⟩ := represent easy 0
    refine ⟨C,e,mem,?_⟩
    intro hit
    obtain ⟨n,_,small⟩ := at_decider ok hit
    exact (all n).excludes small
  · rintro ⟨C,e,_,no⟩
    obtain ⟨G,easy,b,_,hit⟩ := observation C e
    exact everywhere_iff_tail.mpr ⟨G,easy,b,fun n lt =>
      (hardest_iff easy n).mpr (fun small => no (hit n lt small))⟩

theorem negative_iff_tested : (¬Everywhere) ↔ ∀ C, ¬¬∃ B, Tested C B := by
  constructor
  · intro no C
    exact collect_negative (fun e mem none => no (fixed_iff.mpr ⟨C,e,mem,none⟩))
  · intro tests yes
    obtain ⟨C,e,mem,none⟩ := fixed_iff.mp yes
    exact tests C (fun valid => valid.elim fun _ h => none (hit_of_test h mem))

theorem negative_iff_windows : (¬Everywhere) ↔ ∀ C, ¬∀ B, Survives C B := by
  refine negative_iff_tested.trans ⟨?_,?_⟩
  · intro tests C all
    exact tests C (fun found => found.elim fun B ok => survived_iff.mp (all B) ok)
  · intro no C none
    exact no C (fun B => survived_iff.mpr (fun yes => none ⟨B,yes⟩))

theorem varying_obstruction (eq : PeqNP) :
    ∃ C, ∀ D, C ≤ D → ∀ B, Survives D B := by
  obtain ⟨C,e,mem,none⟩ := fixed_iff.mp (peak_of_equality eq)
  exact ⟨C,fun _ ge _ => survived_iff.mpr (fun ok =>
    none (hit_of_test (tested_down ok ge) mem))⟩

theorem sufficient (h : ∀ C, ¬∀ B, Survives C B) : ¬PeqNP :=
  negative_suffices (negative_iff_windows.mpr h)

theorem witness (h : ∀ C, ¬∀ B, Survives C B) : Window.Witness :=
  Universal.witness_iff.mp (sufficient h)

end PNP.Pure.Tape.Peak.Obstruction

#print axioms PNP.Pure.Tape.Peak.Obstruction.time_mono
#print axioms PNP.Pure.Tape.Peak.Obstruction.tested_down
#print axioms PNP.Pure.Tape.Peak.Obstruction.observation
#print axioms PNP.Pure.Tape.Peak.Obstruction.tests_of_one
#print axioms PNP.Pure.Tape.Peak.Obstruction.at_decider
#print axioms PNP.Pure.Tape.Peak.Obstruction.hit_of_test
#print axioms PNP.Pure.Tape.Peak.Obstruction.one_iff_tested
#print axioms PNP.Pure.Tape.Peak.Obstruction.one_iff_unbounded
#print axioms PNP.Pure.Tape.Peak.Obstruction.fixed_iff
#print axioms PNP.Pure.Tape.Peak.Obstruction.negative_iff_tested
#print axioms PNP.Pure.Tape.Peak.Obstruction.negative_iff_windows
#print axioms PNP.Pure.Tape.Peak.Obstruction.varying_obstruction
#print axioms PNP.Pure.Tape.Peak.Obstruction.sufficient
#print axioms PNP.Pure.Tape.Peak.Obstruction.witness
