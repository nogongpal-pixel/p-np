import PNP.PureCatalogue

/-!
# Finite tables for a three-cell encoding

A preparation state remembers at most one three-bit tag and a finite
control phase. Simulation carries one state of the original machine.
-/

namespace PNP.Pure.Tape.Lift

-- Use the same generation of helper names in both builds. The derived
-- equality for State exports a global match auxiliary with a hygiene index.
set_option genInjectivity false

abbrev Tag := Bool × Bool × Bool

inductive State (Q : Type)
  | start
  | read
  | second (a : Bool)
  | third (a b : Bool)
  | seek (t : Tag)
  | popOne (t : Tag)
  | popTwo (t : Tag)
  | popThree (t : Tag)
  | returning (value : Bool)
  | skipOne
  | skipTwo
  | home
  | answer (yes : Bool)
  | simulate (q : Q)
  | runLeft (q : Q) (last : Bool)
  | runRight (q : Q) (last : Bool)
  deriving DecidableEq

variable {Q Γ : Type}

def stateEq (d : DecidableEq Q) : DecidableEq (State Q) :=
  letI := d
  inferInstance

inductive Kind
  | blank
  | mark
  | raw (value : Bool)
  deriving DecidableEq

abbrev Cell (Γ : Type) := Bool × Kind × Γ

def cellsEq (d : DecidableEq Γ) : DecidableEq (Cell Γ) :=
  letI := d
  inferInstance

def bits := [false,true]

theorem allBits (b : Bool) : b ∈ bits :=
  match b with
  | false => .head _
  | true => .tail _ (.head _)

def tags : List Tag := cross Prod.mk (cross Prod.mk bits bits) bits

theorem allTags (t : Tag) : t ∈ tags :=
  cross_has Prod.mk (allBits t.1) (cross_has Prod.mk (allBits t.2.1) (allBits t.2.2))

def kinds : List Kind := [.blank,.mark,.raw false,.raw true]

theorem allKinds (v : Kind) : v ∈ kinds :=
  match v with
  | .blank => .head _
  | .mark => .tail _ (.head _)
  | .raw false => .tail _ (.tail _ (.head _))
  | .raw true => .tail _ (.tail _ (.tail _ (.head _)))

def page (t : Tag) (q : Q) : List (State Q) :=
  [.start, .read, .second t.1, .third t.1 t.2.1, .seek t, .popOne t, .popTwo t, .popThree t,
   .returning t.1, .skipOne, .skipTwo, .home, .answer t.1, .simulate q,
   .runLeft q t.1, .runRight q t.1]

def ticket (z : Q) : State Q → Tag × Q
  | .second b | .returning b | .answer b => ((b,false,false), z)
  | .third a b => ((a,b,false),z)
  | .seek t | .popOne t | .popTwo t | .popThree t => (t,z)
  | .simulate q => ((false,false,false), q)
  | .runLeft q b | .runRight q b => ((b,false,false), q)
  | .start | .read | .skipOne | .skipTwo | .home => ((false,false,false), z)

theorem member (z : Q) (q : State Q) :
    q ∈ page (ticket z q).1 (ticket z q).2 := by
  cases q <;> repeat first | exact .head _ | apply List.Mem.tail

variable (M : Machine Q Γ)

def states : List (State Q) :=
  Catalogue.collect (fun t => Catalogue.collect (page t) M.states) tags

def symbols : List (Cell Γ) :=
  cross Prod.mk (cross Prod.mk M.symbols kinds) bits

theorem allStates (q : State Q) : q ∈ states M :=
  Catalogue.collect_mem _ (allTags (ticket M.start q).1)
    (Catalogue.collect_mem _ (M.allStates (ticket M.start q).2) (member M.start q))

theorem allSymbols (a : Cell Γ) : a ∈ symbols M :=
  cross_has Prod.mk (allBits a.1) (cross_has Prod.mk (allKinds a.2.1) (M.allSymbols a.2.2))

end PNP.Pure.Tape.Lift

#print axioms PNP.Pure.Tape.Lift.allStates
#print axioms PNP.Pure.Tape.Lift.allSymbols
