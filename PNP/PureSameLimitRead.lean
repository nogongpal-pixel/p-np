import PNP.PureSameClash
import PNP.PurePruneParity
import PNP.PureUniversalInitial
import PNP.PureEncodingLengths

/-!
# Reading one flag selected by a clocked state

The trial A is fixed. Its observed state can be tested in P. For each
fixed state index, a bounded position test reads the corresponding
acceptance flag from the input. The language makes no assertion that
an arbitrary input actually describes the trial.
-/

namespace PNP.Pure.Tape.DiagonalTime.Control

open Universal Slice Cursor

def flag (j : Nat) : Family :=
  fun n x => ∃ R, R ≤ n ∧ HeaderOK x R ∧ Lift.stream x (spot R 4 j 0 0 0 0) = true

theorem flag_p (j : Nat) : InP (flag j) := by
  apply Holds.closed
  unfold flag
  apply some_pos
  have var := current emptyCtx
  exact (Universal.head_readable var).and
    (Universal.flag_form (fun _ => 0) var.expr 4 (Cursor.number _ j))

def control (A : Uniform.Trial) : Family :=
  fun n x => flag (Index.stateIndex A.machine (Seen A x)) n x

def fromStates (A : Uniform.Trial) (states : List A.Q) : Family :=
  fun n x => ∃ q ∈ states, Seen A x = q ∧ flag (Index.stateIndex A.machine q) n x

theorem from_states_p (A : Uniform.Trial) (states : List A.Q) : InP (fromStates A states) := by
  induction states with
  | nil =>
    apply Branch.transfer (Pruning.both (flag_p 0) (Pruning.opposite (flag_p 0)))
    intro n x
    exact ⟨fun hit => hit.elim fun _ bad => (nomatch bad.1), fun h => (h.2 h.1).elim⟩
  | cons q qs ih =>
    have test := Pruning.both (observation_in_p A q) (flag_p (Index.stateIndex A.machine q))
    apply Branch.transfer (Constant.union_p test ih)
    intro n x
    constructor
    · rintro ⟨s, mem, yes⟩
      cases mem with
      | head => exact .inl yes
      | tail _ rest => exact .inr ⟨s, rest, yes⟩
    · intro hit
      cases hit with
      | inl yes => exact ⟨q, .head _, yes⟩
      | inr yes =>
        obtain ⟨s, mem, p⟩ := yes
        exact ⟨s, .tail _ mem, p⟩

theorem control_p (A : Uniform.Trial) : InP (control A) := by
  apply Branch.transfer (from_states_p A A.machine.states)
  intro n x
  constructor
  · exact fun yes => ⟨Seen A x, A.machine.allStates _, rfl, yes⟩
  · rintro ⟨q, _, eq, hit⟩
    subst q
    exact hit

end PNP.Pure.Tape.DiagonalTime.Control

#print axioms PNP.Pure.Tape.DiagonalTime.Control.flag_p
#print axioms PNP.Pure.Tape.DiagonalTime.Control.from_states_p
#print axioms PNP.Pure.Tape.DiagonalTime.Control.control_p
