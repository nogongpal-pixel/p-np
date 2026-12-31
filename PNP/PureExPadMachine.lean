import PNP.PurePadRounds

/-!
# A fixed finite control for groups of d input letters

The outer scan records the remainder in a finite state. A complete group
requests one doubling. The used track marks the prepared prefix, the
bound track marks its length before a doubling, and the inner track
marks the positions already visited in this doubling.
-/

namespace PNP.Pure.Tape.Pad.ExPad

open PNP.Pure.Tape.Pad.Prefix

set_option genInjectivity false

inductive Dest (d : Nat)
  | inspect (r : Fin d)
  | duplicate
  | grow
  | launch
  deriving DecidableEq

inductive Mode (Q : Type) (d : Nat)
  | boot
  | seed
  | inspect (r : Fin d)
  | duplicate
  | grow
  | reset
  | erase
  | back (dst : Dest d)
  | run (q : Q)
  deriving DecidableEq

variable {Q Γ : Type} {d : Nat}

def modeEq (eq : DecidableEq Q) : DecidableEq (Mode Q d) :=
  letI := eq
  inferInstance

def cards (v : Q × Fin d) : List (Mode Q d) :=
  [.boot,.seed,.inspect v.2,.duplicate,.grow,.reset,.erase,
    .back (.inspect v.2),.back .duplicate,.back .grow,.back .launch,.run v.1]

def beginIndex (hd : 0 < d) : Fin d := ⟨0,hd⟩

def select (hd : 0 < d) (s : Q) : Mode Q d → Q × Fin d
  | .run q => (q,beginIndex hd)
  | .inspect r | .back (.inspect r) => (s,r)
  | .boot | .seed | .duplicate | .grow | .reset | .erase |
    .back .duplicate | .back .grow | .back .launch => (s,beginIndex hd)

theorem listed (hd : 0 < d) (s : Q) (z : Mode Q d) :
    z ∈ cards (select hd s z) := by
  cases z with
  | back dst => cases dst <;> (repeat first | exact .head _ | apply List.Mem.tail)
  | _ => repeat first | exact .head _ | apply List.Mem.tail

def bump (r : Fin d) : Dest d :=
  if h : r.val+1 < d then .inspect ⟨r.val+1,h⟩ else .duplicate

def report (f : Q → Bool) : Mode Q d → Bool
  | .run q => f q
  | .boot | .seed | .inspect _ | .duplicate | .grow | .reset | .erase | .back _ => false

def renew (z : Symbol Γ) : Symbol Γ :=
  { z with bound := z.used, inner := z.raw.isSome }

variable (M : Machine Q Γ)

def modes (d : Nat) : List (Mode Q d) :=
  Catalogue.collect cards (cross Prod.mk (positions d) M.states)

theorem all_modes (hd : 0 < d) (z : Mode Q d) : z ∈ modes M d :=
  let v := select hd M.start z
  Catalogue.collect_mem cards
    (cross_has Prod.mk (M.allStates v.1) (positions_all _ v.2)) (listed hd M.start z)

def jump : Dest d → Mode Q d
  | .inspect r => .inspect r
  | .duplicate => .duplicate
  | .grow => .grow
  | .launch => .run M.start

variable (mark : Option Bool → Γ) (hd : 0 < d)

def initialSymbol (r : Option Bool) :=
  cell M mark r false r.isSome false r.isSome r.isSome

def insert (z : Symbol Γ) : Symbol Γ :=
  { write mark z with bound := true }

def go (s : Mode Q d) (z : Symbol Γ) : Instruction (Mode Q d) (Symbol Γ) :=
  match s with
  | .boot => ⟨.seed,{z with origin := true},.stay⟩
  | .seed =>
    if z.used then ⟨.seed,z,.right⟩
    else ⟨.back (.inspect (beginIndex hd)),insert mark z,.stay⟩
  | .inspect r =>
    if z.outer then ⟨.inspect r,z,.right⟩
    else if z.raw.isSome then ⟨.back (bump r),{z with outer := true},.stay⟩
    else ⟨.back .launch,z,.stay⟩
  | .duplicate =>
    if z.inner then ⟨.duplicate,z,.right⟩
    else if z.bound then ⟨.back .grow,{z with inner := true},.stay⟩
    else if z.used then ⟨.duplicate,z,.right⟩
    else ⟨.reset,z,.stay⟩
  | .grow =>
    if z.used then ⟨.grow,z,.right⟩
    else ⟨.back .duplicate,write mark z,.stay⟩
  | .reset =>
    if z.origin then ⟨.inspect (beginIndex hd),z,.stay⟩ else ⟨.erase,z,.left⟩
  | .erase => ⟨.reset,renew z,.stay⟩
  | .back dst =>
    if z.origin then ⟨jump M dst,z,.stay⟩ else ⟨.back dst,z,.left⟩
  | .run q =>
    let act := M.rule q z.value
    ⟨.run act.next,{z with value := act.write},act.move⟩

theorem go_absorbing (s : Mode Q d) (halt : report M.halted s = true) (z : Symbol Γ) :
    go M mark hd s z = ⟨s,z,.stay⟩ := by
  cases s <;> try exact Bool.noConfusion (show false = true from halt)
  exact congrArg (fun act : Instruction Q Γ =>
    Instruction.mk (Mode.run act.next) {z with value := act.write} act.move)
    (M.absorbing _ halt z.value)

def wrapper : Machine (Mode Q d) (Symbol Γ) where
  states := modes M d
  symbols := symbols M
  allStates := all_modes M hd
  allSymbols := all_symbols M
  stateEq := modeEq M.stateEq
  symbolEq := symbolEq M.symbolEq
  start := .boot
  blank := initialSymbol M mark none
  code b := initialSymbol M mark (some b)
  distinct h := nomatch h
  nonblank _ h := nomatch h
  rule := go M mark hd
  halted := report M.halted
  accept := report M.accept
  absorbing := go_absorbing M mark hd

theorem rules : Implements (wrapper M mark hd) M Mode.run Symbol.value :=
  fun _ _ => ⟨rfl,rfl,rfl⟩

end PNP.Pure.Tape.Pad.ExPad

#print axioms PNP.Pure.Tape.Pad.ExPad.listed
#print axioms PNP.Pure.Tape.Pad.ExPad.all_modes
#print axioms PNP.Pure.Tape.Pad.ExPad.go_absorbing
#print axioms PNP.Pure.Tape.Pad.ExPad.rules
