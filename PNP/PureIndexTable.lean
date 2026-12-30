import PNP.PureIndexPair

/-!
# Encoding a finite machine as natural numbers

Describe the start state, blank, both input letters, transition table,
accept bits and halt bits. The entries of each table are indexed by
first occurrences in the machine's exhaustive lists. The decoder is
total even on codes with no valid machine description.
-/

namespace PNP.Pure.Tape.Index

set_option genInjectivity false

structure Description where
  start : Nat
  blank : Nat
  zero : Nat
  one : Nat
  rows : Nat
  answers : Nat
  stops : Nat

def serialize (d : Description) : Nat :=
  pack d.start (pack d.blank (pack d.zero (pack d.one (pack d.rows (pack d.answers d.stops)))))

def parse (i : Nat) : Description :=
  withPair i fun initial a =>
  withPair a fun blank b =>
  withPair b fun off c =>
  withPair c fun on d =>
  withPair d fun rows e =>
  withPair e fun answers stops =>
    ⟨initial,blank,off,on,rows,answers,stops⟩

theorem parse_serialize (d : Description) : parse (serialize d) = d := by
  unfold parse serialize
  rw [with_pack, with_pack, with_pack, with_pack, with_pack, with_pack]

def direction : Move → Nat
  | .left => 0
  | .stay => 1
  | .right => 2

def readDirection : Nat → Move
  | 0 => .left
  | 1 => .stay
  | _+2 => .right

theorem read_direction : ∀ m, readDirection (direction m) = m
  | .left | .stay | .right => rfl

def readInstruction (i : Nat) : Instruction Nat Nat :=
  withPair i fun state tail =>
  withPair tail fun symbol move =>
    ⟨state,symbol,readDirection move⟩

def Description.code (d : Description) : Bool → Nat
  | false => d.zero
  | true => d.one

def Description.rule (d : Description) (q a : Nat) : Instruction Nat Nat :=
  readInstruction (field (field d.rows q) a)

def Description.accept (d : Description) (q : Nat) : Bool :=
  readBit (field d.answers q)

def Description.halted (d : Description) (q : Nat) : Bool :=
  readBit (field d.stops q)

variable {Q Γ : Type} (M : Machine Q Γ)

def stateIndex (q : Q) := @address Q M.stateEq q M.states

def symbolIndex (a : Γ) := @address Γ M.symbolEq a M.symbols

theorem state_field (f : Q → Nat) (q : Q) :
    field (table f M.states) (stateIndex M q) = f q :=
  @field_table Q M.stateEq f q M.states (M.allStates q)

theorem symbol_field (f : Γ → Nat) (a : Γ) :
    field (table f M.symbols) (symbolIndex M a) = f a :=
  @field_table Γ M.symbolEq f a M.symbols (M.allSymbols a)

def instruction (r : Instruction Q Γ) : Nat :=
  pack (stateIndex M r.next) (pack (symbolIndex M r.write) (direction r.move))

theorem read_instruction (r : Instruction Q Γ) :
    readInstruction (instruction M r) =
      ⟨stateIndex M r.next,symbolIndex M r.write,r.move⟩ := by
  unfold readInstruction instruction
  rw [with_pack, with_pack, read_direction]

def row (q : Q) := table (fun a => instruction M (M.rule q a)) M.symbols

def describe : Description where
  start := stateIndex M M.start
  blank := symbolIndex M M.blank
  zero := symbolIndex M (M.code false)
  one := symbolIndex M (M.code true)
  rows := table (row M) M.states
  answers := table (fun q => bit (M.accept q)) M.states
  stops := table (fun q => bit (M.halted q)) M.states

theorem code_ok : ∀ b, (describe M).code b = symbolIndex M (M.code b)
  | false | true => rfl

theorem rule_ok (q : Q) (a : Γ) :
    (describe M).rule (stateIndex M q) (symbolIndex M a) =
      ⟨stateIndex M (M.rule q a).next,symbolIndex M (M.rule q a).write,(M.rule q a).move⟩ :=
  have outer := state_field M (row M) q
  have inner := symbol_field M (fun x => instruction M (M.rule q x)) a
  have slot := (congrArg (fun c => field c (symbolIndex M a)) outer).trans inner
  (congrArg readInstruction slot).trans (read_instruction M _)

theorem accept_ok (q : Q) : (describe M).accept (stateIndex M q) = M.accept q :=
  (congrArg readBit (state_field M (fun a => bit (M.accept a)) q)).trans (read_bit _)

theorem halted_ok (q : Q) : (describe M).halted (stateIndex M q) = M.halted q :=
  (congrArg readBit (state_field M (fun a => bit (M.halted a)) q)).trans (read_bit _)

def machineCode := serialize (describe M)

theorem parse_machine : parse (machineCode M) = describe M := parse_serialize _

end PNP.Pure.Tape.Index

#print axioms PNP.Pure.Tape.Index.parse_serialize
#print axioms PNP.Pure.Tape.Index.read_direction
#print axioms PNP.Pure.Tape.Index.state_field
#print axioms PNP.Pure.Tape.Index.symbol_field
#print axioms PNP.Pure.Tape.Index.read_instruction
#print axioms PNP.Pure.Tape.Index.code_ok
#print axioms PNP.Pure.Tape.Index.rule_ok
#print axioms PNP.Pure.Tape.Index.accept_ok
#print axioms PNP.Pure.Tape.Index.halted_ok
#print axioms PNP.Pure.Tape.Index.parse_machine
