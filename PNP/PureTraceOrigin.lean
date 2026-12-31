import PNP.PureTraceTimed
import PNP.PureTracePair

/-!
# The origin test

In its first step the machine writes a marker and moves left. In its
second step it accepts precisely when it sees the same marker. A
genuine run starts at the boundary and always accepts. A spurious
positive initial head position forces rejection.
-/

namespace PNP.Pure.Tape.TraceBound.Origin

open Universal Universal.TableauProof

abbrev Pair := Bool × Bool

def entries : List Pair := [(false,false),(false,true),(true,false),(true,true)]

theorem contains : ∀ p : Pair, p ∈ entries
  | (false,false) => .head _
  | (false,true) => .tail _ (.head _)
  | (true,false) => .tail _ (.tail _ (.head _))
  | (true,true) => .tail _ (.tail _ (.tail _ (.head _)))

def rule (q a : Pair) : Instruction Pair Pair :=
  if q.1 then ⟨q,a,.stay⟩
  else if q.2 then ⟨(true,a.1 && a.2),a,.stay⟩
  else ⟨(false,true),(true,true),.left⟩

def machine : Machine Pair Pair where
  states := entries
  symbols := entries
  allStates := contains
  allSymbols := contains
  stateEq := inferInstance
  symbolEq := inferInstance
  start := (false,false)
  blank := (true,false)
  code := fun b => (false,b)
  distinct := fun eq => Bool.false_ne_true (congrArg Prod.snd eq)
  nonblank := fun _ eq => Bool.false_ne_true (congrArg Prod.fst eq)
  rule := rule
  accept := Prod.snd
  halted := Prod.fst
  absorbing := fun _ ok _ => ite_eq_left ok

variable {m n R i t : Nat} {y : Word m} {x : Word n}

theorem two_steps (y : Word m) :
    (machine.after y 2).state = (true,true) := rfl

theorem timed : Timely machine :=
  ⟨fun _ => 2,.constant 2,fun _ _ => rfl⟩

theorem yes (x : Word n) (late : 2 ≤ 2^n) : Accepts machine x :=
  congrArg machine.accept (machine.stable (fullInput x) (t := 2) rfl late)

def shifted (y : Word m) (i : Nat) : Config Pair Pair :=
  ⟨machine.start,i,(machine.load y).cells⟩

theorem ordinary (y : Word m) (i : Nat) :
    (((machine.load y).cells i).1 && ((machine.load y).cells i).2) = false := by
  have off : ∀ j : Nat, let a := (machine.load y).cells j; (a.1 && a.2) = false := by
    intro j
    if lo : j < m then
      have eq : (machine.load y).cells j = machine.code (y ⟨j,lo⟩) := dite_eq_left lo
      dsimp only
      rw [eq]
      rfl
    else
      have eq : (machine.load y).cells j = machine.blank := dite_eq_right lo
      dsimp only
      rw [eq]
      rfl
  exact off i

theorem false_run (y : Word m) (pos : i ≠ 0) :
    (machine.step (machine.step (shifted y i))).state = (true,false) := by
  let c := machine.step (shifted y i)
  have eq : c.cells c.head = (machine.load y).cells i.pred :=
    untouched machine (shifted y i) (Nat.ne_of_lt (Nat.pred_lt pos))
  change (true,(c.cells c.head).1 && (c.cells c.head).2) = _
  rw [eq,ordinary]

theorem downward (c : Config Pair Pair) : (machine.step c).head ≤ c.head := by
  change advance c.head (rule c.state (c.cells c.head)).move ≤ c.head
  unfold rule
  cases c.state.1 <;> cases c.state.2 <;> first | exact Nat.le_refl _ | exact Nat.pred_le _

theorem trapped (c : Config Pair Pair) (j : Nat) :
    (future machine c j).head ≤ c.head := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih => exact Nat.le_trans (downward _) ih

theorem future_bad (y : Word m) (pos : i ≠ 0) (late : 2 ≤ t) :
    machine.accept (future machine (shifted y i) t).state = false := by
  have eq : (future machine (shifted y i) 2).state = (true,false) := false_run y pos
  exact congrArg machine.accept (persistent machine eq rfl late)

theorem trapped_mark {L : Nat} {z : Data} (size : TableauProof.Fits machine L R n)
    (spec : ProgramAt z R (Index.describe machine)) (valid : Tableau z L R n)
    {c : Config Pair Pair} (inRange : c.head ≤ L) (start : Marked machine z L 0 c)
    (t : Nat) (late : t ≤ L) : Marked machine z L t (future machine c t) := by
  induction t with
  | zero => exact start
  | succ j ih =>
    have before := Nat.le_of_succ_le late
    have step := valid.2.1 j before late
    exact marked_step machine size spec _
      (Nat.le_trans (trapped c j) inRange) (Nat.le_trans (trapped c (j+1)) inRange)
      (ih before) step.1 step.2

theorem forces_origin {T : Table} (size : TableauProof.Fits machine (2^n) R n)
    (start : Starts (code machine R) x) (valid : Evidence x R T) (late : 2 ≤ 2^n)
    (low : i ≤ 2^n) : T 2 0 i 0 0 0 = true ↔ i = 0 := by
  have spec := prefix_program machine start T
  have initial := marked_after machine size spec (port_source _ _ (fun _ => rfl))
    valid.1 valid.2 0 (Nat.zero_le _)
  constructor
  · intro extra
    if eq : i = 0 then exact eq else
      let c := shifted (fullInput x) i
      have tagged : Marked machine (ports x R T) (2^n) 0 c := ⟨initial.1,extra,initial.2.2⟩
      have last := trapped_mark size spec valid.2 (c := c) low tagged _ (Nat.le_refl _)
      have bound := state_le machine size.2.2.2.1 (future machine c (2^n)).state
      have accepts := (answer machine spec bound).mp (valid.2.2.2 _ bound last.1)
      exact (Bool.false_ne_true ((future_bad (fullInput x) eq late).symm.trans accepts)).elim
  · intro eq
    subst i
    exact initial.2.1

end PNP.Pure.Tape.TraceBound.Origin

#print axioms PNP.Pure.Tape.TraceBound.Origin.contains
#print axioms PNP.Pure.Tape.TraceBound.Origin.two_steps
#print axioms PNP.Pure.Tape.TraceBound.Origin.timed
#print axioms PNP.Pure.Tape.TraceBound.Origin.yes
#print axioms PNP.Pure.Tape.TraceBound.Origin.ordinary
#print axioms PNP.Pure.Tape.TraceBound.Origin.false_run
#print axioms PNP.Pure.Tape.TraceBound.Origin.downward
#print axioms PNP.Pure.Tape.TraceBound.Origin.trapped
#print axioms PNP.Pure.Tape.TraceBound.Origin.future_bad
#print axioms PNP.Pure.Tape.TraceBound.Origin.trapped_mark
#print axioms PNP.Pure.Tape.TraceBound.Origin.forces_origin
