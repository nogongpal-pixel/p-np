import PNP.PureSameLimitRead

/-!
# Agreement on the selected headers

On a relabeling of the fixed trial, the control language reads the
same bit as the projected language. This agreement is restricted to
the headers inside this proof.
-/

namespace PNP.Pure.Tape.DiagonalTime.Control

open Universal Clash Slice

variable {m R d k : Nat}

theorem header_ok (A : Uniform.Trial) (R : Nat) (w : Word m) (a : A.Q → Bool) :
    HeaderOK (sample A R w a) R := by
  let B := relabeled A.machine a
  have start := extend_prefix (dual B) R w
  exact ⟨(start.2 R (head_long R)).trans (header_zero _ _),
    fun i lt => (start.2 i (Nat.lt_of_lt_of_le lt
      (Nat.le_trans (Nat.le_succ _) (head_long _)))).trans (header_one _ lt)⟩

theorem flag_read (A : Uniform.Trial) (room : Room A.machine R) (w : Word m)
    (a : A.Q → Bool) (s : A.Q) :
    Lift.stream (sample A R w a) (spot R 4 (Index.stateIndex A.machine s) 0 0 0 0) =
      !(a s) := by
  let B := dual (relabeled A.machine a)
  have fit : Index.stateIndex A.machine s ≤ R :=
    Nat.le_trans (@Index.address_bound _ A.machine.stateEq s A.machine.states) room.2.1
  have tag : 4 < 6 := by decide
  have z := Nat.zero_le R
  exact ((extend_prefix B R w).2 _ (spot_lt tag fit z z z z)).trans
    ((header_at (Index.describe B) tag fit z z z z).trans (Index.accept_ok B s))

theorem control_iff (A : Uniform.Trial) (room : Room A.machine R)
    (w : Word m) (a : A.Q → Bool) :
    control A (headSize R+m) (sample A R w a) ↔ a (observe A R w a) ≠ true := by
  have head := header_ok A R w a
  have bit := flag_read A room w a (observe A R w a)
  constructor
  · rintro ⟨S, _, test, hit⟩
    have eq := header_unique test head
    subst S
    exact (Window.invert_iff _).mp (bit.symm.trans hit)
  · intro no
    have low := Nat.le_trans (Nat.le_succ R) (head_long R)
    exact ⟨R, Nat.le_trans low (Nat.le_add_right _ _), head,
      bit.trans ((Window.invert_iff _).mpr no)⟩

theorem on_samples (A : Uniform.Trial) (halt : Settled A) (room : Room A.machine R)
    (w : Word m) (a : A.Q → Bool) :
    control A (headSize R+m) (sample A R w a) ↔
      project (cost A.time) (headSize R+m) (sample A R w a) :=
  (control_iff A room w a).trans (sample_iff A halt room w a).symm

theorem control_suffixes (A : Uniform.Trial) (all : CoversBudget A d) (k : Nat) :
    Suffixes (control A) d k (headThreshold A k) := by
  intro m w
  let R := radius A k
  obtain ⟨a, b, less, same, off, on⟩ := opposite_labels A.machine.stateEq (observe A R w)
    A.machine.states A.machine.allStates
  have room := enough A k
  exact ⟨Code (relabeled A.machine a) R, Code (relabeled A.machine b) R,
    ⟨(control_iff A room w a).mpr (Bool.eq_false_iff.mp off),
      fun yes => (control_iff A room w b).mp yes on,
      code_prefix _ _ (above A k) w, all _ _ _ same⟩,
    append_sub (code_sub _ less _) (fun _ h => h)⟩

end PNP.Pure.Tape.DiagonalTime.Control

#print axioms PNP.Pure.Tape.DiagonalTime.Control.header_ok
#print axioms PNP.Pure.Tape.DiagonalTime.Control.flag_read
#print axioms PNP.Pure.Tape.DiagonalTime.Control.control_iff
#print axioms PNP.Pure.Tape.DiagonalTime.Control.on_samples
#print axioms PNP.Pure.Tape.DiagonalTime.Control.control_suffixes
