import PNP.PureHeadsFlags

/-!
# Single-tape realization of the finite control

A scan finds the selected marker. The landing state remembers both
the new control label and the old key. It sets the selected marker at
the landing cell before the head returns to the origin. Exit labels
are observed only between complete simulated transitions.
-/

namespace PNP.Pure.Tape.Heads

set_option genInjectivity false

variable {I Q : Type}

inductive Stage (I Q : Type)
  | boot
  | scan (q : Q)
  | place (q : Q) (i : I)
  | back (q : Q)
  deriving DecidableEq

def letters : List (Option Bool) := [none, some false, some true]

theorem all_letters (v : Option Bool) : v ∈ letters :=
  match v with
  | none => .head _
  | some false => .tail _ (.head _)
  | some true => .tail _ (.tail _ (.head _))

def turn (v : Option Bool) : Move → Move
  | .left => .left
  | .stay => .stay
  | .right => if v.isSome then .right else .stay

def answer : Option Bool → Bool
  | some b => b
  | none => false

variable (C : Control I Q)

abbrev Cell := Bool × Option Bool × Flags C.keys

def stageEq : DecidableEq (Stage I Q) :=
  letI := C.keyEq
  letI := C.stateEq
  inferInstance

def cellEq : DecidableEq (Cell C) :=
  letI := flagsEq C.keys
  inferInstance

def stages : List (Stage I Q) :=
  .boot :: (C.states.map Stage.scan ++
    (cross Stage.place C.keys C.states ++ C.states.map Stage.back))

theorem all_stages : ∀ q, q ∈ stages C
  | .boot => .head _
  | .scan q => .tail _ (List.mem_append_left _ (mapped_mem Stage.scan (C.allStates q)))
  | .place q i => .tail _ (List.mem_append_right _
      (List.mem_append_left _ (cross_has Stage.place (C.allStates q) (C.covers i))))
  | .back q => .tail _ (List.mem_append_right _
      (List.mem_append_right _ (mapped_mem Stage.back (C.allStates q))))

def symbols : List (Cell C) := cross Prod.mk (cross Prod.mk (flags C.keys) letters) bits

theorem all_symbols (a : Cell C) : a ∈ symbols C :=
  cross_has Prod.mk (all_bits a.1)
    (cross_has Prod.mk (all_letters a.2.1) (all_flags C.keys a.2.2))

def fresh (v : Option Bool) : Cell C := (false,v,uniform false C.keys)

def origin (v : Option Bool) : Cell C := (true,v,uniform true C.keys)

def found (i : I) (a : Cell C) : Bool := read C.keyEq i C.keys a.2.2

def paint (i : I) (b : Bool) (a : Cell C) : Cell C :=
  (a.1,a.2.1,mark C.keyEq i b C.keys a.2.2)

def action (q : Q) (a : Cell C) : Instruction (Stage I Q) (Cell C) :=
  let v := C.act q a.1 a.2.1
  ⟨.place v.1 (C.key q),paint C (C.key q) false a,turn a.2.1 v.2⟩

def rule (s : Stage I Q) (a : Cell C) : Instruction (Stage I Q) (Cell C) :=
  match s with
  | .boot => ⟨.scan C.start,origin C a.2.1,.stay⟩
  | .scan q =>
    if (C.exit q).isSome then ⟨s,a,.stay⟩
    else if found C (C.key q) a then action C q a else ⟨s,a,.right⟩
  | .place q i => ⟨.back q,paint C i true a,.stay⟩
  | .back q => if a.1 then ⟨.scan q,a,.stay⟩ else ⟨s,a,.left⟩

def stopped : Stage I Q → Bool
  | .scan q => (C.exit q).isSome
  | .boot | .place _ _ | .back _ => false

def accepted : Stage I Q → Bool
  | .scan q => answer (C.exit q)
  | .boot | .place _ _ | .back _ => false

theorem absorbing (s : Stage I Q) (halt : stopped C s = true) (a : Cell C) :
    rule C s a = ⟨s,a,.stay⟩ := by
  cases s <;> try exact Bool.noConfusion (show false = true from halt)
  exact ite_eq_left halt

def machine : Machine (Stage I Q) (Cell C) where
  states := stages C
  symbols := symbols C
  allStates := all_stages C
  allSymbols := all_symbols C
  stateEq := stageEq C
  symbolEq := cellEq C
  start := .boot
  blank := fresh C none
  code b := fresh C (some b)
  distinct h := nomatch h
  nonblank _ h := nomatch h
  rule := rule C
  halted := stopped C
  accept := accepted C
  absorbing := absorbing C

end PNP.Pure.Tape.Heads

#print axioms PNP.Pure.Tape.Heads.Stage.boot.sizeOf_spec
#print axioms PNP.Pure.Tape.Heads.Stage.scan.sizeOf_spec
#print axioms PNP.Pure.Tape.Heads.Stage.place.sizeOf_spec
#print axioms PNP.Pure.Tape.Heads.Stage.back.sizeOf_spec
#print axioms PNP.Pure.Tape.Heads.all_letters
#print axioms PNP.Pure.Tape.Heads.all_stages
#print axioms PNP.Pure.Tape.Heads.all_symbols
#print axioms PNP.Pure.Tape.Heads.absorbing
