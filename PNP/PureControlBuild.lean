import PNP.PureControlBlock

/-!
# Linking the instructions of a bounded cursor program

Each primitive contributes one internal label. Branching uses three
disjoint label sets. Repeating a body redirects the false exit to the
start of the same finite body. Control transfers consume no extra head
transitions because the next label already encodes the destination.
-/

namespace PNP.Pure.Tape.Cursor.ControlCode

def leaf (i : Nat) (f : Bool → Option Bool → Bool) (d : Option Move) : Block where
  State := Unit
  states := [()]
  covers := fun _ => .head _
  eq := inferInstance
  start := ()
  key := fun _ => i
  act := fun _ z w => (.inr (f z w),d)

abbrev Fork (A L R : Block) := Sum A.State (Sum L.State R.State)

def leftLabel {A L R : Block} (q : L.State) : Fork A L R := .inr (.inl q)

def rightLabel {A L R : Block} (q : R.State) : Fork A L R := .inr (.inr q)

def nextArm (A L R : Block) : Bool → Target (Fork A L R)
  | true => .inl (leftLabel L.start)
  | false => .inl (rightLabel R.start)

def branchLabels (A L R : Block) : List (Fork A L R) :=
  A.states.map Sum.inl ++ (L.states.map leftLabel ++ R.states.map rightLabel)

theorem branch_covers (A L R : Block) : ∀ q, q ∈ branchLabels A L R
  | .inl q => List.mem_append_left _ (mapped_mem Sum.inl (A.covers q))
  | .inr (.inl q) => List.mem_append_right _
      (List.mem_append_left _ (mapped_mem leftLabel (L.covers q)))
  | .inr (.inr q) => List.mem_append_right _
      (List.mem_append_right _ (mapped_mem rightLabel (R.covers q)))

def branchKey (A L R : Block) : Fork A L R → Nat
  | .inl q => A.key q
  | .inr (.inl q) => L.key q
  | .inr (.inr q) => R.key q

def branchAct (A L R : Block) : Fork A L R → Bool → Option Bool → Action (Fork A L R)
  | .inl q,z,w => rewire Sum.inl (nextArm A L R) (A.act q z w)
  | .inr (.inl q),z,w => rewire leftLabel Sum.inr (L.act q z w)
  | .inr (.inr q),z,w => rewire rightLabel Sum.inr (R.act q z w)

def branchBlock (A L R : Block) : Block where
  State := Fork A L R
  states := branchLabels A L R
  covers := branch_covers A L R
  eq := letI := A.eq; letI := L.eq; letI := R.eq; inferInstance
  start := .inl A.start
  key := branchKey A L R
  act := branchAct A L R

theorem test_link (A L R : Block) :
    Link A (branchBlock A L R) Sum.inl (nextArm A L R) :=
  ⟨fun _ => rfl,fun _ _ _ => rfl⟩

theorem left_link (A L R : Block) :
    Link L (branchBlock A L R) leftLabel Sum.inr :=
  ⟨fun _ => rfl,fun _ _ _ => rfl⟩

theorem right_link (A L R : Block) :
    Link R (branchBlock A L R) rightLabel Sum.inr :=
  ⟨fun _ => rfl,fun _ _ _ => rfl⟩

def nextLoop (A : Block) : Bool → Target A.State
  | true => .inr true
  | false => .inl A.start

def loopBlock (A : Block) : Block where
  State := A.State
  states := A.states
  covers := A.covers
  eq := A.eq
  start := A.start
  key := A.key
  act := fun q z w => rewire id (nextLoop A) (A.act q z w)

theorem loop_link (A : Block) : Link A (loopBlock A) id (nextLoop A) :=
  ⟨fun _ => rfl,fun _ _ _ => rfl⟩

def assemble : Cmd → Block
  | .test i f => leaf i f none
  | .move i d => leaf i (fun _ _ => true) (some d)
  | .branch c l r => branchBlock (assemble c) (assemble l) (assemble r)
  | .untilTrue c => loopBlock (assemble c)


end PNP.Pure.Tape.Cursor.ControlCode

#print axioms PNP.Pure.Tape.Cursor.ControlCode.branch_covers
#print axioms PNP.Pure.Tape.Cursor.ControlCode.test_link
#print axioms PNP.Pure.Tape.Cursor.ControlCode.left_link
#print axioms PNP.Pure.Tape.Cursor.ControlCode.right_link
#print axioms PNP.Pure.Tape.Cursor.ControlCode.loop_link
