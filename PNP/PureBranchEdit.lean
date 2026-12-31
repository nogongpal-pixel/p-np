import PNP.PureBranchWords

/-!
# Two changes to the input of a one-tape machine

A single marking step records the left boundary on a separate track.
With no leading bit requested the sweep erases the last input bit.
With a leading bit it moves the original symbols one position right.
The original machine starts on the resulting data track at position zero.
-/

namespace PNP.Pure.Tape.Branch.Edit

set_option genInjectivity false

inductive Phase
  | boot
  | seek
  | erase
  | carry (b : Bool)
  | home
  deriving DecidableEq

abbrev State (Q : Type) := Sum Phase Q
abbrev Cell (Γ : Type) := Bool × Option Bool × Γ

variable {Q Γ : Type} {n i : Nat}

def phases : List Phase := [.boot,.seek,.erase,.carry false,.carry true,.home]

theorem all_phases : ∀ p, p ∈ phases
  | .boot => .head _
  | .seek => .tail _ (.head _)
  | .erase => .tail _ (.tail _ (.head _))
  | .carry false => .tail _ (.tail _ (.tail _ (.head _)))
  | .carry true => .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  | .home => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

def letters : List (Option Bool) := [none,some false,some true]

theorem all_letters : ∀ u, u ∈ letters
  | none => .head _
  | some false => .tail _ (.head _)
  | some true => .tail _ (.tail _ (.head _))

def flag (a : Cell Γ) : Cell Γ := (true,a.2)

def write (a : Cell Γ) (v : Γ) : Cell Γ := (a.1,a.2.1,v)

def first : Option Bool → Phase
  | none => .seek
  | some b => .carry b

def seek (a : Cell Γ) : Option Bool → Instruction (State Q) (Cell Γ)
  | none => ⟨.inl .erase,a,.left⟩
  | some _ => ⟨.inl .seek,a,.right⟩

variable (M : Machine Q Γ)

def states : List (State Q) := phases.map Sum.inl ++ M.states.map Sum.inr

theorem all_states : ∀ q, q ∈ states M
  | .inl p => List.mem_append_left _ (mapped_mem _ (all_phases p))
  | .inr q => List.mem_append_right _ (mapped_mem _ (M.allStates q))

def alphabet : List (Cell Γ) := cross Prod.mk (cross Prod.mk M.symbols letters) Lift.bits

theorem all_symbols (a : Cell Γ) : a ∈ alphabet M :=
  cross_has Prod.mk (Lift.allBits a.1) (cross_has Prod.mk (all_letters a.2.1) (M.allSymbols a.2.2))

def carry (a : Cell Γ) (b : Bool) : Option Bool → Instruction (State Q) (Cell Γ)
  | none => ⟨.inl .home,write a (M.code b),.stay⟩
  | some c => ⟨.inl (.carry c),write a (M.code b),.right⟩

def rule (mode : Option Bool) : State Q → Cell Γ → Instruction (State Q) (Cell Γ)
  | .inl .boot, a => ⟨.inl (first mode),flag a,.stay⟩
  | .inl .seek, a => seek a a.2.1
  | .inl .erase, a => ⟨.inl .home,write a M.blank,.stay⟩
  | .inl (.carry b), a => carry M a b a.2.1
  | .inl .home, a =>
    if a.1 then ⟨.inr M.start,a,.stay⟩ else ⟨.inl .home,a,.left⟩
  | .inr q, a =>
    let d := M.rule q a.2.2
    ⟨.inr d.next,write a d.write,d.move⟩

def observe (p : Q → Bool) : State Q → Bool
  | .inl _ => false
  | .inr q => p q

theorem absorbing (mode : Option Bool) (q : State Q) (yes : observe M.halted q = true)
    (a : Cell Γ) : rule M mode q a = ⟨q,a,.stay⟩ := by
  cases q with
  | inl => exact nomatch yes
  | inr q =>
    exact congrArg (fun d : Instruction Q Γ =>
      Instruction.mk (Sum.inr d.next : State Q) (write a d.write) d.move)
      (M.absorbing q yes a.2.2)

def machine (mode : Option Bool) : Machine (State Q) (Cell Γ) where
  states := states M
  symbols := alphabet M
  allStates := all_states M
  allSymbols := all_symbols M
  stateEq := letI := M.stateEq; inferInstance
  symbolEq := letI := M.symbolEq; inferInstance
  start := .inl .boot
  blank := (false,none,M.blank)
  code b := (false,some b,M.code b)
  distinct h := M.distinct (congrArg (fun z : Cell Γ => z.2.2) h)
  nonblank b h := M.nonblank b (congrArg (fun z : Cell Γ => z.2.2) h)
  rule := rule M mode
  halted := observe M.halted
  accept := observe M.accept
  absorbing := absorbing M mode

def direct (mode : Option Bool) : View M (machine M mode) where
  pos := id
  inject _ _ := id
  state := Sum.inr
  read a := a.2.2
  valid _ _ := True
  halt _ := rfl
  accept _ := rfl
  rule _ _ _ _ := ⟨rfl,rfl,True.intro,rfl⟩

def raw (x : Word n) := ((machine M none).load x).cells

def seeded (x : Word n) := put (raw M x) 0 (flag (raw M x 0))

def Origin (a : Nat → Cell Γ) := ∀ i, (a i).1 = decide (i = 0)

theorem boot (mode : Option Bool) (x : Word n) :
    Goes (machine M mode) (machine M mode).start 0 ((machine M mode).load x).cells
      (.inl (first mode)) 0 (seeded M x) 1 :=
  Goes.tick (d := .stay) rfl

theorem raw_marker (x : Word n) (i : Nat) : (raw M x i).1 = false := by
  by_cases h : i < n
  · have eq : raw M x i = (machine M none).code (x ⟨i,h⟩) := dite_eq_left h
    exact congrArg Prod.fst eq
  · have eq : raw M x i = (machine M none).blank := dite_eq_right h
    exact congrArg Prod.fst eq

theorem origin (x : Word n) : Origin (seeded M x) :=
  fun i => if h : i = 0 then h.symm ▸ (show (seeded M x 0).1 = decide (0 = 0) from rfl)
  else (congrArg Prod.fst (put_away _ _ h)).trans ((raw_marker M x i).trans (decide_eq_false h).symm)

theorem unchanged (x : Word n) (i : Nat) : (seeded M x i).2 = (raw M x i).2 := by
  by_cases h : i = 0
  · subst i
    rfl
  · exact congrArg Prod.snd (put_away _ _ h)

theorem inside (x : Word n) (lt : i < n) :
    (seeded M x i).2 = (some (x ⟨i,lt⟩),M.code (x ⟨i,lt⟩)) :=
  have eq : raw M x i = (machine M none).code (x ⟨i,lt⟩) := dite_eq_left lt
  (unchanged M x i).trans (congrArg Prod.snd eq)

theorem outside (x : Word n) (ge : n ≤ i) : (seeded M x i).2 = (none,M.blank) :=
  have eq : raw M x i = (machine M none).blank := dite_eq_right (Nat.not_lt_of_ge ge)
  (unchanged M x i).trans (congrArg Prod.snd eq)

variable {a : Nat → Cell Γ}

theorem Origin.saved (h : Origin a) (j : Nat) (v : Γ) : Origin (put a j (write (a j) v)) := by
  intro i
  by_cases atJ : i = j
  · subst i
    rw [put_here]
    exact h j
  · rw [put_away _ _ atJ]
    exact h i

theorem return_home (mode : Option Bool) (h : Origin a) (i : Nat) :
    Goes (machine M mode) (.inl .home) i a (.inr M.start) 0 a (i+1) := by
  have rewind : Goes (machine M mode) (.inl .home) i a (.inl .home) 0 a i := by
    apply Goes.left _ _ _ (Nat.zero_le _)
    intro j positive _
    have clear : ¬ (a j).1 = true :=
      fun on => Nat.ne_of_lt positive (((truth _).mp ((h j).symm.trans on)).symm)
    exact ite_eq_right clear
  have stop : (a 0).1 = true := h 0
  exact rewind.follow (Goes.pass (d := .stay) (ite_eq_left stop))

end PNP.Pure.Tape.Branch.Edit

#print axioms PNP.Pure.Tape.Branch.Edit.all_phases
#print axioms PNP.Pure.Tape.Branch.Edit.all_letters
#print axioms PNP.Pure.Tape.Branch.Edit.all_states
#print axioms PNP.Pure.Tape.Branch.Edit.all_symbols
#print axioms PNP.Pure.Tape.Branch.Edit.absorbing
#print axioms PNP.Pure.Tape.Branch.Edit.boot
#print axioms PNP.Pure.Tape.Branch.Edit.raw_marker
#print axioms PNP.Pure.Tape.Branch.Edit.origin
#print axioms PNP.Pure.Tape.Branch.Edit.unchanged
#print axioms PNP.Pure.Tape.Branch.Edit.inside
#print axioms PNP.Pure.Tape.Branch.Edit.outside
#print axioms PNP.Pure.Tape.Branch.Edit.Origin.saved
#print axioms PNP.Pure.Tape.Branch.Edit.return_home
