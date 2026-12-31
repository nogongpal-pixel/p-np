import PNP.PurePad

/-!
# Three simulated tape positions in one padded cell

A live state records the source state and one of three offsets. The
stored Boolean marks the tape origin, independently of the three
symbols. It handles a left move at the very first simulated position.
-/

namespace PNP.Pure.Tape.Pad.Triples

abbrev Offset := Option Bool
abbrev Phase (Q : Type) := Option (Q × Offset)
abbrev Block (Γ : Type) := Bool × Γ × Γ × Γ

variable {Q Γ : Type}

def offset : Offset → Nat
  | none => 0
  | some false => 1
  | some true => 2

def place (i : Nat) (r : Offset) := 3*i + offset r

theorem offset_lt : ∀ r, offset r < 3
  | none => by decide
  | some false => by decide
  | some true => by decide

def toOffset : Nat → Offset
  | 0 => none
  | 1 => some false
  | _+2 => some true

theorem roundtrip : ∀ r, toOffset (offset r) = r
  | none | some false | some true => rfl

theorem offset_injective (r s : Offset) (h : offset r = offset s) : r = s :=
  (roundtrip r).symm.trans ((congrArg toOffset h).trans (roundtrip s))

theorem place_injective {i j : Nat} {r s : Offset} (eq : place i r = place j s) :
    i = j ∧ r = s :=
  have first := Lift.at_triple i _ (offset_lt r)
  have second := Lift.at_triple j _ (offset_lt s)
  ⟨first.1.symm.trans ((congrArg Lift.index eq).trans second.1),
    offset_injective _ _ (first.2.symm.trans ((congrArg Lift.slot eq).trans second.2))⟩

def read (z : Block Γ) : Offset → Γ
  | none => z.2.1
  | some false => z.2.2.1
  | some true => z.2.2.2

def replace (z : Block Γ) (a : Γ) : Offset → Block Γ
  | none => (z.1,a,z.2.2)
  | some false => (z.1,z.2.1,a,z.2.2.2)
  | some true => (z.1,z.2.1,z.2.2.1,a)

theorem replace_same (z : Block Γ) : ∀ r, replace z (read z r) r = z
  | none | some false | some true => rfl

theorem replace_mark (z : Block Γ) (a : Γ) : ∀ r, (replace z a r).1 = z.1
  | none | some false | some true => rfl

theorem replace_here (z : Block Γ) (a : Γ) : ∀ r, read (replace z a r) r = a
  | none | some false | some true => rfl

theorem replace_away (z : Block Γ) (a : Γ) :
    ∀ r s, s ≠ r → read (replace z a r) s = read z s
  | none, some false, _ | none, some true, _ | some false, none, _
  | some true, none, _ | some false, some true, _ | some true, some false, _ => rfl
  | none, none, h | some false, some false, h | some true, some true, h => False.elim (h rfl)

def back (origin : Bool) : Offset → Offset × Move
  | none => if origin then (none,.stay) else (some true,.left)
  | some false => (none,.stay)
  | some true => (some false,.stay)

def ahead : Offset → Offset × Move
  | none => (some false,.stay)
  | some false => (some true,.stay)
  | some true => (none,.right)

def turn (origin : Bool) (r : Offset) : Move → Offset × Move
  | .left => back origin r
  | .stay => (r,.stay)
  | .right => ahead r

theorem turn_correct (i : Nat) (r : Offset) (d : Move) (o : Bool)
    (mark : o = decide (i = 0)) :
    place (advance i (turn o r d).2) (turn o r d).1 = advance (place i r) d := by
  subst o
  cases r with
  | none => cases i <;> cases d <;> rfl
  | some b => cases b <;> cases d <;> rfl

def offsets : List Offset := [none,some false,some true]

theorem offset_all : ∀ r, r ∈ offsets
  | none => .head _
  | some false => .tail _ (.head _)
  | some true => .tail _ (.tail _ (.head _))

variable (M : Machine Q Γ)

def phases : List (Phase Q) := none :: (cross Prod.mk offsets M.states).map some

def alphabet : List (Block Γ) :=
  cross Prod.mk (cross Prod.mk (cross Prod.mk M.symbols M.symbols) M.symbols) Lift.bits

theorem phase_all : ∀ q, q ∈ phases M
  | none => .head _
  | some (q,r) => .tail _ (mapped_mem some (cross_has Prod.mk (M.allStates q) (offset_all r)))

theorem block_all (z : Block Γ) : z ∈ alphabet M :=
  cross_has Prod.mk (Lift.allBits z.1) (cross_has Prod.mk (M.allSymbols z.2.1)
    (cross_has Prod.mk (M.allSymbols z.2.2.1) (M.allSymbols z.2.2.2)))

theorem phase_count : (phases M).length = 3*M.states.length + 1 :=
  congrArg Nat.succ ((mapped_length some _).trans ((cross_size _ _ _).trans (Nat.mul_comm _ _)))

theorem block_count :
    (alphabet M).length = 2*(M.symbols.length*(M.symbols.length*M.symbols.length)) :=
  (cross_size _ _ _).trans (congrArg (2*·) ((cross_size _ _ _).trans
    (congrArg (M.symbols.length*·) (cross_size _ _ _))))

def encoded (v : Lift.Tag) : Block Γ :=
  (false,M.code v.1,M.code v.2.1,M.code v.2.2)

def vacant : Block Γ := (false,M.blank,M.blank,M.blank)

def extra : Block Γ := encoded M Lift.hole

def flag (z : Block Γ) : Block Γ := (true,z.2)

def translate (z : Block Γ) (r : Offset) (a : Instruction Q Γ) :
    Instruction (Phase Q) (Block Γ) :=
  let motion := turn z.1 r a.move
  ⟨some (a.next,motion.1),replace z a.write r,motion.2⟩

def rule : Phase Q → Block Γ → Instruction (Phase Q) (Block Γ)
  | none, z => ⟨some (M.start,none),flag z,.stay⟩
  | some (q,r), z => translate z r (M.rule q (read z r))

def observe (p : Q → Bool) : Phase Q → Bool
  | none => false
  | some (q,_) => p q

theorem absorbing (s : Phase Q) (yes : observe M.halted s = true) (z : Block Γ) :
    rule M s z = ⟨s,z,.stay⟩ := by
  cases s with
  | none => exact nomatch yes
  | some pair =>
    obtain ⟨q,r⟩ := pair
    change translate z r (M.rule q (read z r)) = _
    rw [M.absorbing q yes]
    exact congrArg (fun b => Instruction.mk (some (q,r)) b Move.stay) (replace_same z r)

def packed : Machine (Phase Q) (Block Γ) where
  states := phases M
  symbols := alphabet M
  allStates := phase_all M
  allSymbols := block_all M
  stateEq := letI := M.stateEq; inferInstance
  symbolEq := letI := M.symbolEq; inferInstance
  start := none
  blank := vacant M
  code b := encoded M (Lift.fixed b)
  distinct h := M.distinct (congrArg (fun z : Block Γ => z.2.2.1) h)
  nonblank b h := M.nonblank b (congrArg (fun z : Block Γ => z.2.2.1) h)
  rule := rule M
  halted := observe M.halted
  accept := observe M.accept
  absorbing := absorbing M

theorem sizes :
    (packed M).states.length = 3*M.states.length+1 ∧
    (packed M).symbols.length = 2*(M.symbols.length*(M.symbols.length*M.symbols.length)) :=
  ⟨phase_count M,block_count M⟩

end PNP.Pure.Tape.Pad.Triples

#print axioms PNP.Pure.Tape.Pad.Triples.offset_lt
#print axioms PNP.Pure.Tape.Pad.Triples.roundtrip
#print axioms PNP.Pure.Tape.Pad.Triples.offset_injective
#print axioms PNP.Pure.Tape.Pad.Triples.place_injective
#print axioms PNP.Pure.Tape.Pad.Triples.replace_same
#print axioms PNP.Pure.Tape.Pad.Triples.replace_mark
#print axioms PNP.Pure.Tape.Pad.Triples.replace_here
#print axioms PNP.Pure.Tape.Pad.Triples.replace_away
#print axioms PNP.Pure.Tape.Pad.Triples.turn_correct
#print axioms PNP.Pure.Tape.Pad.Triples.offset_all
#print axioms PNP.Pure.Tape.Pad.Triples.phase_all
#print axioms PNP.Pure.Tape.Pad.Triples.block_all
#print axioms PNP.Pure.Tape.Pad.Triples.phase_count
#print axioms PNP.Pure.Tape.Pad.Triples.block_count
#print axioms PNP.Pure.Tape.Pad.Triples.absorbing
#print axioms PNP.Pure.Tape.Pad.Triples.sizes
