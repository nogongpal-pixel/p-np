import PNP.PureSameHeaders

/-!
# A collision for every prescribed suffix

A fixed halting trial A observes the input made from its own header
and a suffix. Its acceptance label is allowed to vary in the header.
Every such header is tested against the same clock of A. Opposite
labels selected at the same state force opposite membership.
-/

namespace PNP.Pure.Tape.DiagonalTime.Clash

open Universal Slice Window

variable {m R d k n : Nat}

def sample (A : Uniform.Trial) (R : Nat) (w : Word m) (a : A.Q → Bool) :=
  append (Code (relabeled A.machine a) R) w

def observe (A : Uniform.Trial) (R : Nat) (w : Word m) (a : A.Q → Bool) :=
  Seen A (sample A R w a)

theorem sample_iff (A : Uniform.Trial) (halt : Settled A) (room : Room A.machine R)
    (w : Word m) (a : A.Q → Bool) :
    project (cost A.time) (headSize R+m) (sample A R w a) ↔ a (observe A R w a) ≠ true := by
  let B := relabeled A.machine a
  let y := sample A R w a
  let t := A.time (headSize R+m)
  have run : (B.after y t).state = (A.machine.after y t).state :=
    congrArg Config.state (Uniform.relabel A.machine a y t)
  have stop : B.halted (B.after y t).state = true :=
    (congrArg A.machine.halted run).trans (halt _ y)
  have rev : project (cost A.time) (headSize R+m) y ↔ B.result y t ≠ true :=
    reversal B room (extend_prefix (dual B) R w) (Nat.le_add_left _ _) rfl stop
      (Nat.le_add_right _ _)
  have eq : B.result y t = a (observe A R w a) := congrArg a run
  rw [eq] at rev
  exact rev

theorem collision (A : Uniform.Trial) (halt : Settled A) (room : Room A.machine R)
    (high : k < R) (w : Word m) :
    ∃ u v : Word (headSize R),
      project (cost A.time) (headSize R+m) (append u w) ∧
      ¬project (cost A.time) (headSize R+m) (append v w) ∧
      Prefix k (append u w) (append v w) ∧ Coincide A (append u w) (append v w) ∧
      Sub (append v w) (append u w) := by
  obtain ⟨a, b, less, same, off, on⟩ := opposite_labels A.machine.stateEq (observe A R w)
    A.machine.states A.machine.allStates
  exact ⟨Code (relabeled A.machine a) R, Code (relabeled A.machine b) R,
    (sample_iff A halt room w a).mpr (Bool.eq_false_iff.mp off),
    fun yes => (sample_iff A halt room w b).mp yes on,
    code_prefix _ _ high w, same, append_sub (code_sub _ less _) (fun _ h => h)⟩

def Opposed (F : Family) (d k : Nat) (x y : Word n) :=
  F n x ∧ ¬F n y ∧ Prefix k x y ∧ ∀ i, i ≤ d → Against (budget i) x y

def CoversBudget (A : Uniform.Trial) (d : Nat) :=
  ∀ n (x y : Word n), Coincide A x y → ∀ i, i ≤ d → Against (budget i) x y

theorem observations (d : Nat) : ∃ A, Settled A ∧ CoversBudget A d := by
  let frames := (window d).map budget
  obtain ⟨A, halt, proj⟩ := refine_list (bundle frames)
  refine ⟨A, halt, ?_⟩
  intro n x y eq i low
  exact bundle_covers frames (proj n n x y eq) (budget i) (mapped_mem budget (window_mem low))

def radius (A : Uniform.Trial) (k : Nat) :=
  k + 2 + (A.machine.states.length + A.machine.symbols.length)

theorem above (A : Uniform.Trial) (k : Nat) : k < radius A k :=
  Nat.le_trans (Nat.le_succ (k+1)) (Nat.le_add_right _ _)

theorem enough (A : Uniform.Trial) (k : Nat) : Room A.machine (radius A k) :=
  ⟨Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _),
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _),
    Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)⟩

def Suffixes (F : Family) (d k H : Nat) :=
  ∀ m (w : Word m), ∃ u v : Word H,
    Opposed F d k (append u w) (append v w) ∧ Sub (append v w) (append u w)

theorem headers (A : Uniform.Trial) (halt : Settled A) (projected : CoversBudget A d)
    (k : Nat) : Suffixes (project (cost A.time)) d k (headSize (radius A k)) := by
  intro m w
  obtain ⟨u, v, yes, no, pre, eq, below⟩ :=
    collision A halt (enough A k) (above A k) w
  exact ⟨u, v, ⟨yes, no, pre, projected _ _ _ eq⟩, below⟩

end PNP.Pure.Tape.DiagonalTime.Clash

#print axioms PNP.Pure.Tape.DiagonalTime.Clash.sample_iff
#print axioms PNP.Pure.Tape.DiagonalTime.Clash.collision
#print axioms PNP.Pure.Tape.DiagonalTime.Clash.observations
#print axioms PNP.Pure.Tape.DiagonalTime.Clash.above
#print axioms PNP.Pure.Tape.DiagonalTime.Clash.enough
#print axioms PNP.Pure.Tape.DiagonalTime.Clash.headers
