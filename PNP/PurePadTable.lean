import PNP.PurePadWalk

/-!
# Finite control for two changes of unary prefix length

The parameter single chooses between adding one cell and multiplying
the prefix length by the input length. The input, unary markers and
simulated symbols are separate fields, so the data symbol can coincide
with any of the old symbols, including blank.
-/

namespace PNP.Pure.Tape.Pad.Prefix

set_option genInjectivity false

structure Symbol (Γ : Type) where
  origin : Bool
  raw : Option Bool
  bound : Bool
  outer : Bool
  inner : Bool
  used : Bool
  value : Γ
  deriving DecidableEq

inductive Target
  | visit
  | grow
  | launch
  deriving DecidableEq

inductive State (Q : Type)
  | boot
  | outer
  | inner
  | grow
  | reset
  | erase
  | back (dst : Target)
  | run (s : Q)
  deriving DecidableEq

variable {Q Γ : Type}

def symbolEq (d : DecidableEq Γ) : DecidableEq (Symbol Γ) :=
  letI := d
  inferInstance

def stateEq (d : DecidableEq Q) : DecidableEq (State Q) :=
  letI := d
  inferInstance

def assemble (a : Bool × Option Bool × Bool) (b : Lift.Tag × Γ) : Symbol Γ :=
  ⟨a.1,a.2.1,a.2.2,b.1.1,b.1.2.1,b.1.2.2,b.2⟩

def letters : List (Option Bool) := [none,some false,some true]

theorem all_letters (a : Option Bool) : a ∈ letters :=
  match a with
  | none => .head _
  | some false => .tail _ (.head _)
  | some true => .tail _ (.tail _ (.head _))

def page (s : Q) : List (State Q) :=
  [.boot,.outer,.inner,.grow,.reset,.erase,.back .visit,.back .grow,.back .launch,.run s]

def source (s : Q) : State Q → Q
  | .run q => q
  | .boot | .outer | .inner | .grow | .reset | .erase | .back _ => s

theorem in_page (s : Q) (z : State Q) : z ∈ page (source s z) := by
  cases z with
  | back t => cases t <;> (repeat first | exact .head _ | apply List.Mem.tail)
  | _ => repeat first | exact .head _ | apply List.Mem.tail

variable (M : Machine Q Γ)

def symbols : List (Symbol Γ) :=
  cross assemble (cross Prod.mk M.symbols Lift.tags)
    (cross Prod.mk (cross Prod.mk Lift.bits letters) Lift.bits)

theorem all_symbols (z : Symbol Γ) : z ∈ symbols M :=
  cross_has assemble (u := (z.origin,z.raw,z.bound)) (v := ((z.outer,z.inner,z.used),z.value))
    (cross_has Prod.mk (Lift.allBits _) (cross_has Prod.mk (all_letters _) (Lift.allBits _)))
    (cross_has Prod.mk (Lift.allTags _) (M.allSymbols _))

def states : List (State Q) := Catalogue.collect page M.states

theorem all_states (z : State Q) : z ∈ states M :=
  Catalogue.collect_mem page (M.allStates (source M.start z)) (in_page M.start z)

def fresh (r : Option Bool) : Symbol Γ :=
  ⟨false,r,false,false,false,false,plain M r⟩

def resume : Target → State Q
  | .visit => .inner
  | .grow => .grow
  | .launch => .run M.start

def resultBit (f : Q → Bool) : State Q → Bool
  | .run s => f s
  | .boot | .outer | .inner | .grow | .reset | .erase | .back _ => false

variable (mark : Option Bool → Γ) (single : Bool)

def tagged (r : Option Bool) : Symbol Γ :=
  ⟨false,r,true,false,false,single,if single then mark r else plain M r⟩

def next (single : Bool) : Target := if single then .launch else .visit

def enter (single : Bool) : State Q := if single then .grow else .outer

def write (a : Symbol Γ) : Symbol Γ :=
  { a with used := true, value := mark a.raw }

def rule (s : State Q) (a : Symbol Γ) : Instruction (State Q) (Symbol Γ) :=
  match s with
  | .boot => ⟨enter single, {a with origin := true}, .stay⟩
  | .outer =>
    if a.outer then ⟨.outer, a, .right⟩
    else if a.raw.isSome then ⟨.back .visit, {a with outer := true}, .stay⟩
    else ⟨.back .launch, a, .stay⟩
  | .inner =>
    if a.inner then ⟨.inner, a, .right⟩
    else if a.bound then ⟨.back .grow, {a with inner := true}, .stay⟩
    else ⟨.reset, a, .stay⟩
  | .grow =>
    if a.used then ⟨.grow, a, .right⟩
    else ⟨.back (next single), write mark a, .stay⟩
  | .reset =>
    if a.origin then ⟨.outer, a, .stay⟩ else ⟨.erase, a, .left⟩
  | .erase => ⟨.reset, {a with inner := false}, .stay⟩
  | .back dst =>
    if a.origin then ⟨resume M dst, a, .stay⟩ else ⟨.back dst, a, .left⟩
  | .run q =>
    let d := M.rule q a.value
    ⟨.run d.next, {a with value := d.write}, d.move⟩

theorem absorbing (s : State Q) (h : resultBit M.halted s = true) (a : Symbol Γ) :
    rule M mark single s a = ⟨s,a,.stay⟩ := by
  cases s <;> try exact Bool.noConfusion (show false = true from h)
  exact congrArg (fun d : Instruction Q Γ =>
    Instruction.mk (State.run d.next) {a with value := d.write} d.move)
    (M.absorbing _ h a.value)

def machine : Machine (State Q) (Symbol Γ) where
  states := states M
  symbols := symbols M
  allStates := all_states M
  allSymbols := all_symbols M
  stateEq := stateEq M.stateEq
  symbolEq := symbolEq M.symbolEq
  start := .boot
  blank := fresh M none
  code b := fresh M (some b)
  distinct h := nomatch h
  nonblank _ h := nomatch h
  rule := rule M mark single
  halted := resultBit M.halted
  accept := resultBit M.accept
  absorbing := absorbing M mark single

theorem implements : Implements (machine M mark single) M State.run Symbol.value :=
  fun _ _ => ⟨rfl,rfl,rfl⟩

end PNP.Pure.Tape.Pad.Prefix

#print axioms PNP.Pure.Tape.Pad.Prefix.all_letters
#print axioms PNP.Pure.Tape.Pad.Prefix.in_page
#print axioms PNP.Pure.Tape.Pad.Prefix.all_symbols
#print axioms PNP.Pure.Tape.Pad.Prefix.all_states
#print axioms PNP.Pure.Tape.Pad.Prefix.absorbing
#print axioms PNP.Pure.Tape.Pad.Prefix.implements
