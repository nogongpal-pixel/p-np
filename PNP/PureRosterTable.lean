import PNP.PureIndexBound

/-!
# From raw descriptions to finite legal machines

A header must fit the capacity C and give three distinct tape letters.
State and tape lists both use every index in Fin C. On an out-of-range
transition field we retain the current value of that field. Every halted
state is absorbing, including states unreachable from the start.
-/

namespace PNP.Pure.Tape.Roster

open PNP.Pure.Tape.Index

set_option genInjectivity false

structure Entry where
  Q : Type
  Γ : Type
  machine : Machine Q Γ

variable {C : Nat} {d : Description}

abbrev Legal (C : Nat) (d : Description) :=
  d.start < C ∧ d.blank < C ∧ d.code false < C ∧ d.code true < C ∧
  d.code false ≠ d.code true ∧ d.code false ≠ d.blank ∧ d.code true ≠ d.blank

theorem legal_letter (ok : Legal C d) : ∀ b, d.code b < C
  | false => ok.2.2.1
  | true => ok.2.2.2.1

theorem legal_nonblank (ok : Legal C d) : ∀ b, d.code b ≠ d.blank
  | false => ok.2.2.2.2.2.1
  | true => ok.2.2.2.2.2.2

def keepInRange (old : Fin C) (i : Nat) : Fin C :=
  if h : i < C then ⟨i,h⟩ else old

theorem keep_valid (old i : Fin C) : keepInRange old i.val = i :=
  dite_eq_left i.isLt

def fitRule (q a : Fin C) (r : Instruction Nat Nat) : Instruction (Fin C) (Fin C) :=
  ⟨keepInRange q r.next,keepInRange a r.write,r.move⟩

theorem fit_valid (q a u v : Fin C) (m : Move) :
    fitRule q a ⟨u.val,v.val,m⟩ = ⟨u,v,m⟩ :=
  congrArg (fun f => f m) (congr (congrArg Instruction.mk (keep_valid q u)) (keep_valid a v))

def guarded (d : Description) (q a : Fin C) : Instruction (Fin C) (Fin C) :=
  if d.halted q.val then ⟨q,a,.stay⟩ else fitRule q a (d.rule q.val a.val)

theorem guard_stop (q a : Fin C) (stop : d.halted q.val = true) :
    guarded d q a = ⟨q,a,.stay⟩ := ite_eq_left stop

theorem guard_step (q a : Fin C) (go : d.halted q.val ≠ true) :
    guarded d q a = fitRule q a (d.rule q.val a.val) := ite_eq_right go

def realize (ok : Legal C d) : Machine (Fin C) (Fin C) where
  states := positions C
  symbols := positions C
  allStates := positions_all C
  allSymbols := positions_all C
  stateEq := inferInstance
  symbolEq := inferInstance
  start := ⟨d.start,ok.1⟩
  blank := ⟨d.blank,ok.2.1⟩
  code := fun b => ⟨d.code b,legal_letter ok b⟩
  distinct := fun eq => ok.2.2.2.2.1 (congrArg Fin.val eq)
  nonblank := fun b eq => legal_nonblank ok b (congrArg Fin.val eq)
  rule := guarded d
  accept := fun q => d.accept q.val
  halted := fun q => d.halted q.val
  absorbing := fun q stop a => guard_stop q a stop

def entry (ok : Legal C d) : Entry := ⟨Fin C,Fin C,realize ok⟩

def ExactSize (C : Nat) (e : Entry) :=
  e.machine.states.length = C ∧ e.machine.symbols.length = C

theorem entry_size (ok : Legal C d) : ExactSize C (entry ok) :=
  ⟨positions_length C, positions_length C⟩

theorem zero_illegal (d : Description) : ¬Legal 0 d :=
  fun bad => Nat.not_lt_zero _ bad.1

end PNP.Pure.Tape.Roster

#print axioms PNP.Pure.Tape.Roster.legal_letter
#print axioms PNP.Pure.Tape.Roster.legal_nonblank
#print axioms PNP.Pure.Tape.Roster.keep_valid
#print axioms PNP.Pure.Tape.Roster.fit_valid
#print axioms PNP.Pure.Tape.Roster.guard_stop
#print axioms PNP.Pure.Tape.Roster.guard_step
#print axioms PNP.Pure.Tape.Roster.entry_size
#print axioms PNP.Pure.Tape.Roster.zero_illegal
