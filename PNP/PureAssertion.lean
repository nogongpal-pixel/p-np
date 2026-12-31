import PNP.PureAbsentRead
import PNP.PureTruth
import PNP.PureExTime

/-!
# Conditional exponential lower bounds in single-exponential time

All lengths past the threshold are covered. The antecedent is
the equality of the uniform language classes in this model.
-/

namespace PNP.Pure.Tape.TraceBound


variable {F : Family} {Q Γ : Type} {M : Machine Q Γ} {R : Nat}

theorem Exponential.change {G : Family} (hard : Exponential F) {h : Nat}
    (same : ∀ m, h ≤ m → ∀ x, F m x ↔ G m x) : Exponential G := by
  obtain ⟨K,H,pos,all⟩ := hard
  refine ⟨K,H+h,pos,?_⟩
  intro m late p ok
  exact all m (Nat.le_trans (Nat.le_add_right _ _) late) p
    (fun x => (same m (Nat.le_trans (Nat.le_add_left _ _) late) x).trans (ok x))

theorem trimmed_exponential (hard : Exponential (Raw M R)) : Exponential (Absent.trim M R) :=
  hard.change (h := 6) (fun _ large _ => ⟨fun bit => ⟨large,bit⟩,fun yes => yes.2⟩)

def AssertionA : Prop := ∃ F, InE F ∧ Exponential F

theorem hard_trace (quick : InP Question) (marks : ∀ r, InP (Absent.negative r)) :
    ∃ (Q Γ : Type) (M : Machine Q Γ) (R : Nat), Legal M R ∧
      InE (Absent.trim M R) ∧ Exponential (Absent.trim M R) := by
  obtain ⟨d,hd,hard⟩ := exponential quick
  obtain ⟨Q,Γ,M,R,legal,lower⟩ := raw_exponential hd hard
  exact ⟨Q,Γ,M,R,legal,Absent.trimmed_in_e legal (marks R),trimmed_exponential lower⟩

theorem assertion_of_equality (eq : PeqNP) : AssertionA := by
  obtain ⟨_,_,_,_,_,exp,low⟩ := hard_trace (Test.quick eq)
    (fun r => (eq _).mpr (Absent.negative_np r))
  exact ⟨_,exp,low⟩

theorem gap_of_no_assertion (no : ¬ AssertionA) : ¬PeqNP :=
  fun eq => no (assertion_of_equality eq)

theorem hard_outside_np (eq : PeqNP) :
    ∃ F, InE F ∧ Exponential F ∧ ¬Small F ∧ ¬InNP F := by
  obtain ⟨F,exp,hard⟩ := assertion_of_equality eq
  exact ⟨F,exp,hard,hard.not_small,fun np => hard.not_small (p_subset_small ((eq F).mpr np))⟩

def RecurrentUpper (F : Family) : Prop :=
  ∀ K H : Nat, 0 < K → ∃ m, H ≤ m ∧ ∃ p : Program (Fin m),
    Solves p (F m) ∧ p.size^K ≤ 2^m

theorem RecurrentUpper.excludes (upper : RecurrentUpper F) : ¬Exponential F := by
  rintro ⟨K,H,pos,hard⟩
  obtain ⟨m,late,p,ok,small⟩ := upper K H pos
  exact Nat.not_lt_of_ge small (hard m late p ok)

theorem gap_of_recurrence
    (often : ∀ G, InE G → RecurrentUpper G) : ¬PeqNP := by
  apply gap_of_no_assertion
  rintro ⟨G,exp,hard⟩
  exact (often G exp).excludes hard

end PNP.Pure.Tape.TraceBound

#print axioms PNP.Pure.Tape.TraceBound.Exponential.change
#print axioms PNP.Pure.Tape.TraceBound.trimmed_exponential
#print axioms PNP.Pure.Tape.TraceBound.hard_trace
#print axioms PNP.Pure.Tape.TraceBound.assertion_of_equality
#print axioms PNP.Pure.Tape.TraceBound.gap_of_no_assertion
#print axioms PNP.Pure.Tape.TraceBound.hard_outside_np
#print axioms PNP.Pure.Tape.TraceBound.RecurrentUpper.excludes
#print axioms PNP.Pure.Tape.TraceBound.gap_of_recurrence
