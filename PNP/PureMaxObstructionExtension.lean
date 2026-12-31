import PNP.PureMaxObstructionTime

/-!
# Extending bounded halting computations to a total language in E

The length threshold depends only on the additive exponent constant.
For a machine that misses its clock no value is prescribed there.
-/

namespace PNP.Pure.Tape.Peak.Obstruction

open TraceBound

variable {Q Γ : Type} {n u v c d H : Nat} {F : Family}

def Terminates (M : Machine Q Γ) (x : Word n) (s : Nat) : Prop :=
  M.halted (M.after x s).state = true

def Observes (M : Machine Q Γ) (F : Family) (H : Nat) (t : Nat → Nat) : Prop :=
  ∀ n, H ≤ n → ∀ x : Word n, Terminates M x (t n) → (F n x ↔ M.result x (t n) = true)

theorem resume (M : Machine Q Γ) (x : Word n) (halt : Terminates M x u) (le : u ≤ v) :
    Terminates M x v ∧ M.result x v = M.result x u :=
  have run := M.stable x halt le
  ⟨(congrArg M.halted run).trans halt,congrArg M.accept run⟩

def Room (H : Nat) : Prop :=
  ∀ n, H ≤ n → ∀ c : Nat,
    Lift.clock (fun _ => 2^((c+2)*n)) (scale n) ≤ 2^((c+1)*scale n)

theorem reduce (room : Room H) (M : Machine Q Γ)
    (h : Observes (Lift.machine M) F H (fun n => 2^((c+1)*n))) :
    Observes M (Transfer.preimage F (fun n => n)) H (fun n => 2^((c+2)*n)) := by
  intro n le x halt
  obtain ⟨stop,read⟩ := stretched M x halt
  obtain ⟨lateStop,lateRead⟩ := resume (Lift.machine M) (Lift.encode x n)
    stop (room n le c)
  have atScale : H ≤ scale n := Nat.le_trans le (Lift.width_ge n n)
  exact (h _ atScale _ lateStop).trans (bit_congr (lateRead.trans read))

theorem uniform_exponent (room : Room H) (c : Nat) :
    ∀ {Q Γ : Type} (M : Machine Q Γ),
      ∃ F, InE F ∧ Observes M F H (fun n => 2^((c+1)*n)) := by
  induction c with
  | zero =>
    intro _ _ M
    refine ⟨_,timed M,?_⟩
    intro n _ x _
    change M.result x (2^n) = true ↔ M.result x (2^(1*n)) = true
    rw [Nat.one_mul]
  | succ c ih =>
    intro _ _ M
    obtain ⟨G,time,run⟩ := ih (Lift.machine M)
    exact ⟨_,pull time,reduce room M run⟩

theorem uniform_extension :
    ∃ H, ∀ (c d : Nat) {Q Γ : Type} (M : Machine Q Γ),
      ∃ F, InE F ∧ Observes M F (H+d) (fun n => 2^(c*n+d)) := by
  obtain ⟨H,room⟩ := scaled_clock
  refine ⟨H,?_⟩
  intro c d _ _ M
  obtain ⟨F,e,read⟩ := uniform_exponent room c M
  refine ⟨F,e,?_⟩
  intro n hn x stop
  have large := Nat.le_trans (Nat.le_add_left d H) hn
  have start := Nat.le_trans (Nat.le_add_right H d) hn
  have more : c*n+d ≤ (c+1)*n :=
    Nat.le_trans (Nat.add_le_add_left large _) (Nat.le_of_eq (Nat.succ_mul c n).symm)
  obtain ⟨halt,eq⟩ := resume M x stop (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) more)
  exact (read n start x halt).trans (bit_congr eq)

end PNP.Pure.Tape.Peak.Obstruction

#print axioms PNP.Pure.Tape.Peak.Obstruction.resume
#print axioms PNP.Pure.Tape.Peak.Obstruction.reduce
#print axioms PNP.Pure.Tape.Peak.Obstruction.uniform_exponent
#print axioms PNP.Pure.Tape.Peak.Obstruction.uniform_extension
