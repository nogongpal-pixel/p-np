import PNP.PureAntiSegment

/-!
# A reachable accepting transition from every early control state

Here one forgets both the tape symbols and the head. The obstruction
persists even for this abstraction, with a path bound depending only on
the fixed control set. The hypothetical reads are not actual tape reads.
-/

namespace PNP.Pure.Tape.TraceBound.Anti

open PNP.Pure.Tape.Index

variable {Q Γ : Type} {n L u R t : Nat} {x : Word n} (M : Machine Q Γ)

def Jump (s q : Q) := ∃ a, (M.rule s a).next = q

def CanStay (s : Q) := ∃ a, M.accept s = true ∧
  (M.rule s a).next = s ∧ (M.rule s a).write = a ∧ direction (M.rule s a).move = 1

theorem control_region (safe : Barrier (Jump M) (M.after x u).state (CanStay M)) :
    Nonempty (Segment M x L u 0 Unit) := by
  obtain ⟨S,first,good,closed⟩ := safe
  refine ⟨⟨fun _ => 0,fun _ => Nat.le_refl _,fun _ _ _ => rfl,(),rfl,
    fun _ s _ => S s,fun _ _ _ _ _ => True,first,fun _ _ => True.intro,?_,?_⟩⟩
  · intro _ s _ a _ here _ yes fixed
    exact good s here ⟨a,yes,congrArg Instruction.next fixed,congrArg Instruction.write fixed,
      congrArg direction (congrArg Instruction.move fixed)⟩
  · intro _ s _ a _ here _ _ _ _
    exact ⟨(),closed _ _ here ⟨a,rfl⟩,True.intro,fun _ _ _ _ _ => True.intro⟩

theorem control_path (legal : Legal M R) (read : Starts (code M R) x)
    (ok : DiagonalTime.CorrectAt M fixed x t) (early : u ≤ n+n) :
    Escape (Jump M) (M.after x u).state (CanStay M) M.states.length := by
  letI := M.stateEq
  letI := M.symbolEq
  have edges : ∀ s q, Known (Jump M s q) :=
    fun _ _ => known_any M.symbols M.allSymbols _ (fun _ => known _)
  have bad : ∀ s, Known (CanStay M s) :=
    fun _ => known_any M.symbols M.allSymbols _ (fun _ => known _)
  have h := reach_or_barrier M.states M.allStates (Jump M) edges
    (M.after x u).state (CanStay M) bad
  exact h.elim id (fun safe => (no_segment legal read ok (k := 0) early
    (control_region M safe)).elim)

theorem no_halt (legal : Legal M R) (read : Starts (code M R) x)
    (ok : DiagonalTime.CorrectAt M fixed x t) (early : u ≤ n+n) :
    M.halted (M.after x u).state = false := by
  apply Bool.eq_false_iff.mpr
  intro stop
  obtain ⟨_,_,_,path,_,yes,_⟩ := control_path M legal read ok early
  have frozen : ∀ k q, Trail (Jump M) (M.after x u).state k q →
      q = (M.after x u).state := by
    intro k q path
    induction path with
    | start => rfl
    | more _ jump ih =>
      obtain ⟨a,h⟩ := jump
      rw [ih,M.absorbing _ stop] at h
      exact h.symm
  have same := frozen _ _ path
  rw [same] at yes
  exact quiet_scan ok.1 (fixed_lower M legal read ok).1 u yes (M.absorbing _ stop _)

theorem clock_lower (legal : Legal M R) (read : Starts (code M R) x)
    (ok : DiagonalTime.CorrectAt M fixed x t) : n+n < t :=
  Nat.lt_of_not_ge fun early => Bool.false_ne_true ((no_halt M legal read ok early).symm.trans ok.1)

end PNP.Pure.Tape.TraceBound.Anti

#print axioms PNP.Pure.Tape.TraceBound.Anti.control_region
#print axioms PNP.Pure.Tape.TraceBound.Anti.control_path
#print axioms PNP.Pure.Tape.TraceBound.Anti.no_halt
#print axioms PNP.Pure.Tape.TraceBound.Anti.clock_lower
