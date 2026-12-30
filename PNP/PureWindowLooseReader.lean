import PNP.PureWindowLoose

/-!
# A finite automaton and its single-tape realization

Input streams supply an arbitrary continuation after a finite word.
Only the first n symbols are relevant to the value at n.
-/

namespace PNP.Pure.Tape.Window.Loose

abbrev Bits := Nat → Bool

def extendWord {n : Nat} (x : Word n) : Bits :=
  fun i => if h : i < n then x ⟨i,h⟩ else false

def initial (x : Bits) (n : Nat) : Word n := fun i => x i.val

theorem initial_agrees (x : Bits) (n : Nat) :
    ∀ i, i < n → extendWord (initial x n) i = x i :=
  fun _ h => dite_eq_left h

structure Reader (R : Type) where
  states : List R
  all : ∀ q, q ∈ states
  eq : DecidableEq R
  first : R
  next : R → Bool → R
  out : R → Bool

variable {R : Type} {n t : Nat}

def Reader.walk (A : Reader R) (q : R) (x : Bits) : Nat → R
  | 0 => q
  | t+1 => A.next (walk A q x t) (x t)

def Reader.value (A : Reader R) (x : Bits) (n : Nat) : Bool :=
  A.out (A.walk A.first x n)

def Reader.Fits (A : Reader R) (F : Family) (b : Nat) :=
  ∀ n, n ≤ b → ∀ x : Word n, F n x ↔ A.value (extendWord x) n = true

theorem Reader.walk_agree (A : Reader R) (q : R) {x y : Bits}
    (h : ∀ i, i < n → x i = y i) : A.walk q x n = A.walk q y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change A.next (A.walk q x n) (x n) = A.next (A.walk q y n) (y n)
    exact congr (congrArg A.next (ih fun _ lt => h _ (Nat.lt_succ_of_lt lt)))
      (h n (Nat.lt_succ_self n))

theorem Reader.initial_value (A : Reader R) (x : Bits) (n : Nat) :
    A.value (extendWord (initial x n)) n = A.value x n :=
  congrArg A.out (A.walk_agree _ (initial_agrees x n))

variable (A : Reader R)

def Reader.instruction : Sum R Bool → Option Bool → Instruction (Sum R Bool) (Option Bool)
  | .inl q, some b => ⟨.inl (A.next q b),some b,.right⟩
  | .inl q, none => ⟨.inr (A.out q),none,.stay⟩
  | .inr a, z => ⟨.inr a,z,.stay⟩

def Reader.scanner : Machine (Sum R Bool) (Option Bool) where
  states := .inr false :: .inr true :: A.states.map Sum.inl
  symbols := [none,some false,some true]
  allStates
    | .inr false => .head _
    | .inr true => .tail _ (.head _)
    | .inl q => .tail _ (.tail _ (mapped_mem Sum.inl (A.all q)))
  allSymbols
    | none => .head _
    | some false => .tail _ (.head _)
    | some true => .tail _ (.tail _ (.head _))
  stateEq := letI := A.eq; inferInstance
  symbolEq := inferInstance
  start := .inl A.first
  blank := none
  code := some
  distinct h := nomatch h
  nonblank _ h := nomatch h
  rule := A.instruction
  accept
    | .inl _ => false
    | .inr a => a
  halted
    | .inl _ => false
    | .inr _ => true
  absorbing
    | .inl _, h, _ => nomatch h
    | .inr _, _, _ => rfl

def Reader.Reading (x : Word n) (t : Nat) :=
  let z := A.scanner.after x t
  z.state = .inl (A.walk A.first (extendWord x) t) ∧ z.head = t ∧
    ∀ j, t ≤ j → z.cells j = (A.scanner.load x).cells j

theorem Reader.at_cell {x : Word n} {a : Option Bool} (h : A.Reading x t)
    (cell : (A.scanner.load x).cells t = a) :
    let z := A.scanner.after x t
    A.scanner.rule z.state (z.cells z.head) =
      A.instruction (.inl (A.walk A.first (extendWord x) t)) a :=
  congr (congrArg A.instruction h.1)
    ((congrArg (A.scanner.after x t).cells h.2.1).trans ((h.2.2 t (Nat.le_refl _)).trans cell))

theorem Reader.reading (x : Word n) (le : t ≤ n) : A.Reading x t := by
  induction t with
  | zero => exact ⟨rfl,rfl,fun _ _ => rfl⟩
  | succ t ih =>
    let z := A.scanner.after x t
    have h := ih (Nat.le_of_succ_le le)
    have letter : (A.scanner.load x).cells t = some (extendWord x t) :=
      (show (A.scanner.load x).cells t = some (x ⟨t,le⟩) from dite_eq_left le).trans
        (congrArg some (show extendWord x t = x ⟨t,le⟩ from dite_eq_left le).symm)
    have eq := A.at_cell h letter
    exact ⟨congrArg Instruction.next eq,congr (congrArg advance h.2.1) (congrArg Instruction.move eq),
      fun j ge => (ite_eq_right (show j ≠ z.head from fun e =>
        Nat.not_lt_of_ge ge (Nat.lt_succ_of_le (Nat.le_of_eq (e.trans h.2.1))))).trans
          (h.2.2 j (Nat.le_of_succ_le ge))⟩

theorem Reader.final_state (x : Word n) :
    (A.scanner.after x (n+1)).state = .inr (A.value (extendWord x) n) :=
  have endCell : (A.scanner.load x).cells n = none := dite_eq_right (Nat.lt_irrefl _)
  congrArg Instruction.next (A.at_cell (A.reading x (Nat.le_refl _)) endCell)

theorem Reader.in_p {F : Family} (fits : ∀ b, A.Fits F b) : InP F := by
  refine ⟨_,_,A.scanner,_,Poly.variableN.add (.constant 1),?_⟩
  intro n x
  exact ⟨congrArg A.scanner.halted (A.final_state x),(fits n n (Nat.le_refl _) x).trans
    (bit_congr (congrArg A.scanner.accept (A.final_state x)).symm)⟩

end PNP.Pure.Tape.Window.Loose

#print axioms PNP.Pure.Tape.Window.Loose.initial_agrees
#print axioms PNP.Pure.Tape.Window.Loose.Reader.walk_agree
#print axioms PNP.Pure.Tape.Window.Loose.Reader.initial_value
#print axioms PNP.Pure.Tape.Window.Loose.Reader.at_cell
#print axioms PNP.Pure.Tape.Window.Loose.Reader.reading
#print axioms PNP.Pure.Tape.Window.Loose.Reader.final_state
#print axioms PNP.Pure.Tape.Window.Loose.Reader.in_p
