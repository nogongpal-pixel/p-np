import PNP.PureWindowFixed
import PNP.PureLookup

/-!
# Pool the clocks of a bounded set of candidates

Invalid codes are permitted to stop on an initial segment. Their
usable windows can be handled by a finite table. Valid codes give
one fixed NP language each. The finite pooling argument remains
under double negation throughout.
-/

namespace PNP.Pure.Tape.Window

open PNP.Pure.Tape.Index

variable {i b : Nat} {r s : Frame}

def Handles (s : Frame) (i : Nat) :=
  ∀ b, Admissible (verifier i) b → DFit s b (sectionFamily i)

def NoWitness := ∀ F, InNP F → ¬ ¬ InP F

theorem frame_for_prefix (t : Nat) :
    ∃ r, ∀ i, DFit r t (sectionFamily i) := by
  obtain ⟨C,all⟩ := Lookup.lookup t
  refine ⟨⟨C,_,Poly.variableN.add (.constant 1)⟩,?_⟩
  intro i
  obtain ⟨Q,Γ,M,hQ,hΓ,ok⟩ := all (npListing i) (fun _ _ _ same => npListing_same i same)
  exact ⟨Q,Γ,M,⟨hQ,hΓ⟩,fun n low x => (ok n low x).1,
    fun n low x => bit_congr (ok n low x).2.symm⟩

theorem finite_case (bad : ¬Admissible (verifier i) b) : ∃ s, Handles s i := by
  obtain ⟨s,all⟩ := frame_for_prefix b
  refine ⟨s,?_⟩
  intro a h
  have le : a ≤ b := Nat.le_of_not_lt fun big => bad (h.shrink (Nat.le_of_lt big))
  exact (all i).restrict le

theorem per_code (collapse : NoWitness) (i : Nat) : ¬ ¬ ∃ s, Handles s i := by
  intro no
  have possible : ∀ b, ¬ ¬ Admissible (verifier i) b :=
    fun _ bad => no (finite_case (i := i) bad)
  apply validity possible
  intro ok
  apply collapse (sectionFamily i) (good_in_np ok)
  intro p
  obtain ⟨s,all⟩ := global_d p
  exact no ⟨s,fun b _ => all b⟩

theorem Handles.raise (h : Handles r i) (le : Below r s) : Handles s i :=
  fun b ok => (h b ok).weaken le

theorem pooled (collapse : NoWitness) :
    ∀ B, ¬ ¬ ∃ s, ∀ i, i ≤ B → Handles s i
  | 0 => fun no => per_code collapse 0 fun one => one.elim fun s h =>
      no ⟨s,fun _ le => (Nat.eq_zero_of_le_zero le).symm ▸ h⟩
  | B+1 => fun no => pooled collapse B fun first => first.elim fun r all =>
      per_code collapse (B+1) fun last => last.elim fun s endcase =>
        no ⟨join r s,fun i le => (Nat.lt_or_eq_of_le le).elim
          (fun low => (all i (Nat.le_of_lt_succ low)).raise (inc_left r s))
          (fun eq => eq.symm ▸ endcase.raise (inc_right r s))⟩

def Dominates (r : Frame) (q : Nat → Nat) (s : Frame) :=
  ∀ b F, NFit r q b F → DFit s b F

theorem uniform_pool (collapse : NoWitness) (r : Frame) {q : Nat → Nat} (len : Poly q) :
    ¬ ¬ ∃ s, Dominates r q s := by
  intro no
  obtain ⟨B,encode⟩ := representative r len
  apply pooled collapse B
  intro possible
  obtain ⟨s,all⟩ := possible
  refine no ⟨s,?_⟩
  intro b F fit
  obtain ⟨i,low,_,ok,agree⟩ := encode b F fit
  exact (all i low b ok).transfer agree

theorem under_equality (eq : PeqNP) (r : Frame) {q : Nat → Nat} (len : Poly q) :
    ¬ ¬ ∃ s, Dominates r q s :=
  uniform_pool (fun F np no => no ((eq F).mpr np)) r len

end PNP.Pure.Tape.Window

#print axioms PNP.Pure.Tape.Window.frame_for_prefix
#print axioms PNP.Pure.Tape.Window.finite_case
#print axioms PNP.Pure.Tape.Window.per_code
#print axioms PNP.Pure.Tape.Window.Handles.raise
#print axioms PNP.Pure.Tape.Window.pooled
#print axioms PNP.Pure.Tape.Window.uniform_pool
#print axioms PNP.Pure.Tape.Window.under_equality
