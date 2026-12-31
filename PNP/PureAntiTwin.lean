import PNP.PureAntiPorts
import PNP.PureAntiShield

/-!
# Identical executions cannot determine a short local invariant

One unreachable state has a different acceptance bit. Transitions are all
identical. On every common input the full configurations, output bits and
stopping observations agree at all times. The program prefixes themselves
can differ. We do not assert equality on two different inputs.
-/

namespace PNP.Pure.Tape.TraceBound.Anti

open Universal

variable {Q Γ : Type} {n R : Nat}

def SameRuns (M B : Machine Q Γ) :=
  ∀ n, ∀ x : Word n, ∀ t,
    M.after x t = B.after x t ∧ M.result x t = B.result x t ∧
    M.halted (M.after x t).state = B.halted (B.after x t).state ∧
    ∀ i, M.flag (M.after x t) i = B.flag (B.after x t) i

namespace Probe

def off : Machine State Ink := { machine with accept := fun _ => false }

theorem off_legal : Legal off 11 := ⟨by decide,by decide,by decide⟩

theorem off_config (x : Word n) (t : Nat) : off.after x t = machine.after x t := by
  induction t with
  | zero => rfl
  | succ _ ih => exact congrArg machine.step ih

theorem unreachable (x : Word n) (t : Nat) : (machine.after x t).state ≠ .pass := by
  intro passed
  have eq := (done x).1
  have halt : machine.halted (machine.after x t).state = true :=
    congrArg machine.halted passed
  have both : (State.stop : State) = .pass := by
    rcases Nat.le_total t (clock n) with early | late
    · exact eq.symm.trans ((machine.stable x halt early).trans passed)
    exact eq.symm.trans ((machine.stable x (decides_empty _ x).1 late).symm.trans passed)
  nomatch both

theorem no_positive (x : Word n) (t : Nat) : machine.result x t = false := by
  unfold Machine.result
  have hit := unreachable x t
  cases eq : (machine.after x t).state
  all_goals first | rfl | exact (hit eq).elim

theorem same_runs : SameRuns off machine := by
  intro n x t
  have eq := off_config x t
  exact ⟨eq,(no_positive x t).symm,congrArg (fun c : Cfg => machine.halted c.state) eq,
    fun i => congrArg (fun c => machine.flag c i) eq⟩

theorem off_decides : off.Decides clock (fun _ _ => False) :=
  fun _ x => ⟨(same_runs _ x _).2.2.1.trans (decides_empty _ x).1,
    False.elim,fun yes => Bool.false_ne_true yes⟩

theorem off_local : Local off := by
  let x := code off 11
  have read : Starts (code off 11) x := ⟨Nat.le_refl _,fun _ _ => rfl⟩
  have room := Nat.le_trans (legal_long off_legal read) (Nat.le_add_right _ (headSize 11))
  refine ⟨11,off_legal,fun _ => ⟨_,x,read,0,[],(fun _ hit => nomatch hit),
    Nat.le_trans (by decide : 1 ≤ 8) room,?_⟩⟩
  rintro ⟨_,_,_,_,_,_,_,_,yes,_⟩
  exact Bool.false_ne_true yes

theorem two_certificates (legal : Legal machine R) (lim : R ≤ n+n)
    (long : 8 ≤ n) (x : Word n) :
    Brief off x R (n+n) ∧ ¬Brief machine x R (n+n) :=
  ⟨passive_brief (M := off) ⟨Nat.le_refl _,legal.1,lim,legal.2⟩ (fun _ => rfl) x,
    no_brief legal lim long x⟩

theorem prefix_dichotomy (legal : Legal machine R) (x : Word n) :
    (Starts (code off R) x → fixed n x) ∧
    (Starts (code machine R) x → ¬fixed n x) := by
  constructor
  · intro start
    have size := fixed_size (M := off) legal start
    exact (fixed_iff_brief (M := off) legal start).mpr
      (passive_brief size (fun _ => rfl) x)
  intro start yes
  exact no_brief legal (fixed_size legal start).2.2.1 (legal_long legal start) x
    ((fixed_iff_brief legal start).mp yes)

theorem one_bit : off.rule = machine.rule ∧ off.halted = machine.halted ∧
    off.accept .pass ≠ machine.accept .pass ∧
    (∀ s, s ≠ .pass → off.accept s = machine.accept s) ∧
    SameRuns off machine ∧
    off.Decides clock (fun _ _ => False) ∧ machine.Decides clock (fun _ _ => False) ∧
    Local off ∧ ¬Local machine := by
  refine ⟨rfl,rfl,Bool.false_ne_true,?_,same_runs,off_decides,decides_empty,off_local,
    hard_empty.2.2⟩
  intro s ne
  cases s <;> first | rfl | exact (ne rfl).elim

theorem trace_condition (P : Machine State Ink → Prop)
    (invariant : ∀ M B, SameRuns M B → P M → P B)
    (sound : ∀ M, M.Decides clock (fun _ _ => False) → P M → Local M) : ¬P off :=
  fun yes => hard_empty.2.2 (sound _ decides_empty (invariant _ _ same_runs yes))

end Probe

end PNP.Pure.Tape.TraceBound.Anti

#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.off_legal
#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.off_config
#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.unreachable
#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.no_positive
#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.same_runs
#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.off_decides
#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.off_local
#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.two_certificates
#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.prefix_dichotomy
#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.one_bit
#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.trace_condition
