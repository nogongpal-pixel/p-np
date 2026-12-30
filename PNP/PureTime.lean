import PNP.PureTransition

/-!
# Clocked deterministic polynomial time and shared programs

Compile the initial configuration and each time layer exactly once,
with every reachable tape position included even at time zero.
-/

namespace PNP.Pure.Tape

namespace Machine

variable {Q Γ : Type} (M : Machine Q Γ) {n : Nat}

theorem stable (x : Word n) {t u : Nat} (stop : M.halted (M.after x t).state = true)
    (later : t ≤ u) : (M.after x u).state = (M.after x t).state := by
  induction later with
  | refl => rfl
  | @step j _ ih =>
    let c := M.after x j
    have stopped : M.halted c.state = true := (congrArg M.halted ih).trans stop
    have next := congrArg Instruction.next (M.absorbing c.state stopped (c.cells c.head))
    exact next.trans ih

def perFlag (T : Nat) := 4 + 4 * (M.scans T).length

def perFrame (T : Nat) := M.perFlag T * (M.queries T).length

def total (T : Nat) := 2 * M.states.length + M.perFrame T * (T+1)

theorem unroll {b : Nat} {u : Word n → Bool} {t T : Nat} (ht : t ≤ T)
    (use : ∀ {V : Type} (e : Word n → Input V),
      M.Stored T (fun x => M.after x t) e → Run e u b) :
    Run (raw n) u (b + M.perFrame T * (t+1)) := by
  induction t generalizing b with
  | zero =>
    have init : Run (raw n) u (b + M.perFrame T) :=
      Run.list (k := M.perFlag T) (M.queries T)
        (fun q x => M.flag (M.load x) q)
        (fun q _ => (M.initial q).weaken (Nat.le_add_right _ _))
        (fun e _ ready => use e ready)
    exact init.weaken (Nat.le_of_eq (congrArg (Nat.add b) (Nat.mul_one _).symm))
  | succ t ih =>
    have prev := Nat.le_trans (Nat.le_succ _) ht
    have last : Run (raw n) u (b + M.perFrame T + M.perFrame T * (t+1)) :=
      ih (b := b + M.perFrame T) prev fun e ready =>
        Run.list (k := M.perFlag T) (M.queries T)
          (fun q x => M.flag (M.after x (t+1)) q)
          (fun q mem => (M.transition ready
            (fun x => Nat.le_trans (M.drift x t) prev) q mem).weaken (Nat.le_add_left _ _))
          (fun e' _ next => use e' next)
    exact last.weaken (Nat.le_of_eq ((Nat.add_assoc b _ _).trans
      (congrArg (Nat.add b) (Nat.add_comm (M.perFrame T) _))))

theorem compile (n T : Nat) :
    Run (raw n) (fun x => M.result x T) (M.total T) :=
  M.unroll (Nat.le_refl T) fun _ ready => M.readout ready

def bound (T : Nat) :=
  let q := M.states.length
  let g := M.symbols.length
  2*q + (4 + 4*(q*((T+1)*g))) * (q + ((T+1) + (T+1)*g)) * (T+1)

theorem total_formula (T : Nat) : M.total T = M.bound T :=
  have left := congrArg (fun j => 4 + 4*j) (M.scans_length T)
  have frame := congr (congrArg Nat.mul left) (M.queries_length T)
  congrArg (fun j => 2*M.states.length + j*(T+1)) frame

theorem polynomial {time : Nat → Nat} (clock : Poly time) :
    Poly (fun n => M.bound (time n)) :=
  have width := clock.add (.constant 1)
  have cells := width.mul (.constant M.symbols.length)
  have states := Poly.constant M.states.length
  have probes := states.add (width.add cells)
  have steps := states.mul cells
  have flag := (Poly.constant 4).add ((Poly.constant 4).mul steps)
  ((Poly.constant 2).mul states).add ((flag.mul probes).mul width)

def Decides (time : Nat → Nat) (F : Family) :=
  ∀ (n : Nat) (x : Word n), M.halted (M.after x (time n)).state = true ∧
    (F n x ↔ M.result x (time n) = true)

theorem small {time : Nat → Nat} {F : Family}
    (clock : Poly time) (correct : M.Decides time F) : Small F :=
  ⟨_, M.polynomial clock, fun n =>
    (M.compile n (time n)).elim fun p hp =>
      ⟨p, Nat.le_trans hp.1 (Nat.le_of_eq (M.total_formula _)),
        fun x => (correct n x).2.trans (bit_congr (hp.2 x).symm)⟩⟩

end Machine

def InP (F : Family) :=
  ∃ (Q Γ : Type) (M : Machine Q Γ) (time : Nat → Nat), Poly time ∧ M.Decides time F

theorem p_subset_small {F : Family} (h : InP F) : Small F :=
  h.elim fun _ hq => hq.elim fun _ hΓ =>
    hΓ.elim fun M hm => hm.elim fun _ ht => M.small ht.1 ht.2

theorem excludes_p {F : Family} (mono : ∀ n, Increasing (F n)) (trace : Long F) :
    ¬ InP F :=
  fun h => no_polynomial_family mono trace (p_subset_small h)

end PNP.Pure.Tape

#print axioms PNP.Pure.Tape.Machine.stable
#print axioms PNP.Pure.Tape.Machine.compile
#print axioms PNP.Pure.Tape.Machine.total_formula
#print axioms PNP.Pure.Tape.p_subset_small
#print axioms PNP.Pure.Tape.excludes_p
