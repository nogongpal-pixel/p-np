import PNP.PureControlExec

/-!
# Finite keys and a control with explicit exits

The key type is the interval from zero through the largest address in
the finite list of internal labels. Each label reads a single key and
updates only that key. Both exits use the dummy address zero.
-/

namespace PNP.Pure.Tape.Cursor.ControlCode

variable {S : Type} {n : Nat}

def upper (i j : Nat) := if i ≤ j then j else i

theorem upper_left (i j : Nat) : i ≤ upper i j :=
  if h : i ≤ j then Nat.le_trans h (Nat.le_of_eq (ite_eq_left h).symm)
  else Nat.le_of_eq (ite_eq_right h).symm

theorem upper_right (i j : Nat) : j ≤ upper i j :=
  if h : i ≤ j then Nat.le_of_eq (ite_eq_left h).symm
  else Nat.le_trans ((Nat.le_total i j).resolve_left h) (Nat.le_of_eq (ite_eq_right h).symm)

def cap (f : S → Nat) : List S → Nat
  | [] => 0
  | q::qs => upper (f q) (cap f qs)

theorem cap_mem (f : S → Nat) {q : S} {qs : List S} (h : q ∈ qs) : f q ≤ cap f qs := by
  induction h with
  | head => exact upper_left _ _
  | tail _ _ ih => exact Nat.le_trans ih (upper_right _ _)

abbrev Key (A : Block) := Fin (cap A.key A.states + 1)

def address (A : Block) (q : A.State) : Key A :=
  ⟨A.key q,Nat.succ_le_succ (cap_mem _ (A.covers q))⟩

def indexAt (A : Block) : Target A.State → Key A
  | .inl q => address A q
  | .inr _ => ⟨0,Nat.zero_lt_succ _⟩

def motion : Option Move → Move
  | none => .stay
  | some d => d

def toAction (a : Action S) : Target S × Move := (a.1,motion a.2)

def hardware (A : Block) : Target A.State → Bool → Option Bool → Target A.State × Move
  | .inl q,z,w => toAction (A.act q z w)
  | .inr b,_,_ => (.inr b,.stay)

def exitAt : Target S → Option Bool
  | .inl _ => none
  | .inr b => some b

def labels (A : Block) : List (Target A.State) :=
  .inr false :: .inr true :: A.states.map Sum.inl

theorem labels_cover (A : Block) : ∀ q, q ∈ labels A
  | .inl q => .tail _ (.tail _ (mapped_mem Sum.inl (A.covers q)))
  | .inr false => .head _
  | .inr true => .tail _ (.head _)

def control (A : Block) : Heads.Control (Key A) (Target A.State) where
  keys := positions _
  covers := positions_all _
  keyEq := inferInstance
  states := labels A
  allStates := labels_cover A
  stateEq := letI := A.eq; inferInstance
  start := .inl A.start
  key := indexAt A
  exit := exitAt
  act := hardware A

theorem key_count (A : Block) : (control A).keys.length = cap A.key A.states + 1 :=
  positions_length _

theorem state_count (A : Block) : (control A).states.length = A.states.length + 2 :=
  congrArg (fun k => k+2) (mapped_length Sum.inl A.states)


end PNP.Pure.Tape.Cursor.ControlCode

#print axioms PNP.Pure.Tape.Cursor.ControlCode.upper_left
#print axioms PNP.Pure.Tape.Cursor.ControlCode.upper_right
#print axioms PNP.Pure.Tape.Cursor.ControlCode.cap_mem
#print axioms PNP.Pure.Tape.Cursor.ControlCode.labels_cover
#print axioms PNP.Pure.Tape.Cursor.ControlCode.key_count
#print axioms PNP.Pure.Tape.Cursor.ControlCode.state_count
