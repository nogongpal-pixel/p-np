import PNP.PureHierarchyPrefix

/-!
# One verifier budget against an arbitrary fixed machine frame

The length of the counterexample depends only on the cap. The amount
of certificate space can be taken constant over all input lengths if
we only seek to obstruct the frame on every sufficiently long window.
-/

namespace PNP.Pure.Tape.DiagonalTime

open Universal Window

variable {p q : Nat → Nat} {r s : Frame} {L R n d b : Nat}

theorem fails_here (cap : s.cap ≤ R) (two : 2 ≤ R)
    (low : headSize R ≤ b) (long : horizon s.time (headSize R) ≤ L)
    (len : q (headSize R) = certSize L) : ¬DFit s b (project q) := by
  rintro ⟨Q,Γ,M,size,stop,ok⟩
  let w := Code M R
  have room : Room M R :=
    ⟨two,Nat.le_trans size.1 cap,Nat.le_trans size.2 cap⟩
  have front : Begins (dual M) R w := ⟨Nat.le_refl _,fun _ _ => rfl⟩
  exact wrong M room front (Nat.le_trans (Nat.le_add_left _ _) long) len
    (Nat.le_trans (Nat.le_add_right _ _) long)
    ⟨stop _ low w,ok _ low w⟩

def start (d : Nat) := headSize (d+3)

def need (d : Nat) := horizon (budget d).time (start d)

theorem misses (low : start d ≤ b) (le : need d ≤ L)
    (len : q (start d) = certSize L) : ¬DFit (budget d) b (project q) :=
  fails_here (R := d+3) (Nat.le_refl _) (Nat.le_trans (by decide : 2 ≤ 3)
    (Nat.le_add_left _ _)) low le len

def FitsAll (r : Frame) := ∀ q : Nat → Nat, ∀ b, NFit r q b (project q)

theorem one_frame : ∃ r, FitsAll r := by
  obtain ⟨Q,Γ,M,t,poly,ok⟩ := check_in_p
  let r : Frame := ⟨M.states.length + M.symbols.length,t,poly⟩
  refine ⟨r,fun q _ => ⟨Q,Γ,M,⟨Nat.le_add_right _ _,Nat.le_add_left _ _⟩,
    fun n _ x => (ok n x).1,?_⟩⟩
  exact fun _ _ _ =>
    ⟨fun yes => yes.elim fun y h => ⟨y,(ok _ _).2.mp h⟩,
     fun yes => yes.elim fun y h => ⟨y,(ok _ _).2.mpr h⟩⟩

def FitsPoly (e : Nat) :=
  ∀ q, Poly q → ∀ b, NFit (budget e) q b (project q)

theorem one_budget : ∃ e, FitsPoly e := by
  obtain ⟨r,all⟩ := one_frame
  obtain ⟨e,le⟩ := Window.covered r
  exact ⟨e,fun q poly b => (all q b).weaken poly le⟩

theorem uniform_failure {e : Nat} (fit : FitsPoly e) (poly : Poly q)
    (low : start d ≤ b) (le : need d ≤ L) (len : q (start d) = certSize L) :
    failsAt (budget e) q (budget d) b = true :=
  (fails_iff _ _ _ _).mpr ⟨project q,fit _ poly b,misses low le len⟩

theorem constant_tail :
    ∃ e, ∀ d L, need d ≤ L → ∀ b, start d ≤ b →
      failsAt (budget e) (fun _ => certSize L) (budget d) b = true := by
  obtain ⟨e,all⟩ := one_budget
  exact ⟨e,fun _ _ le _ low => uniform_failure all (.constant _) low le rfl⟩

theorem hard_rows :
    ∃ e, ∀ d, ∃ k, (∀ n, Index.clock k n = certSize (need d)) ∧
      ∀ a, a ≤ d → ∀ b, start d ≤ b → trial e k a b = true := by
  obtain ⟨e,all⟩ := constant_tail
  refine ⟨e,fun d => ?_⟩
  obtain ⟨k,eq⟩ := Index.clock_complete (.constant (certSize (need d)))
  refine ⟨k,fun n => congrArg (fun f => f n) eq,fun a le b low =>
    trial_grow (d := d) (Nat.le_refl _) le ?_⟩
  unfold trial
  rw [eq]
  exact all d (need d) (Nat.le_refl _) b low

end PNP.Pure.Tape.DiagonalTime

#print axioms PNP.Pure.Tape.DiagonalTime.fails_here
#print axioms PNP.Pure.Tape.DiagonalTime.misses
#print axioms PNP.Pure.Tape.DiagonalTime.one_frame
#print axioms PNP.Pure.Tape.DiagonalTime.one_budget
#print axioms PNP.Pure.Tape.DiagonalTime.uniform_failure
#print axioms PNP.Pure.Tape.DiagonalTime.constant_tail
#print axioms PNP.Pure.Tape.DiagonalTime.hard_rows
