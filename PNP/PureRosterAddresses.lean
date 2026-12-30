import PNP.PureRosterTable

/-!
# The address map into the padded state and tape lists

An element that occurs in a list has an address strictly below its
length. Two elements with the same address agree on every table, in
particular on the indicator of one of the two. This works with repeated
list elements. The transition and both flags agree at all used addresses.
-/

namespace PNP.Pure.Tape.Roster

open PNP.Pure.Tape.Index

variable {A Q Γ : Type} {C : Nat}

theorem address_lt [DecidableEq A] (x : A) :
    ∀ l : List A, x ∈ l → address x l < l.length
  | [], bad => nomatch bad
  | y::ys, mem =>
    match decEq x y with
    | .isTrue eq =>
      have first : address x (y::ys) = 0 := ite_eq_left eq
      Nat.lt_of_le_of_lt (Nat.le_of_eq first) (Nat.zero_lt_succ _)
    | .isFalse ne =>
      have rest : address x (y::ys) = address x ys + 1 := ite_eq_right ne
      Nat.lt_of_le_of_lt (Nat.le_of_eq rest) (Nat.succ_lt_succ (address_lt x ys (in_tail mem ne)))

theorem address_injective [DecidableEq A] {x y : A} {l : List A}
    (hx : x ∈ l) (hy : y ∈ l) (eq : address x l = address y l) : x = y :=
  let mark := fun z : A => if z = y then 0 else 1
  have yes : mark y = 0 := ite_eq_left rfl
  have same : mark x = mark y :=
    (field_table mark x l hx).symm.trans <|
      (congrArg (field (table mark l)) eq).trans (field_table mark y l hy)
  match decEq x y with
  | .isTrue h => h
  | .isFalse ne =>
    have no : mark x = 1 := ite_eq_right ne
    nomatch no.symm.trans (same.trans yes)

variable (M : Machine Q Γ)

theorem state_lt (hs : M.states.length ≤ C) (q : Q) : stateIndex M q < C :=
  Nat.lt_of_lt_of_le (@address_lt Q M.stateEq q M.states (M.allStates q)) hs

theorem symbol_lt (ha : M.symbols.length ≤ C) (a : Γ) : symbolIndex M a < C :=
  Nat.lt_of_lt_of_le (@address_lt Γ M.symbolEq a M.symbols (M.allSymbols a)) ha

theorem symbol_distinct {x y : Γ} (h : x ≠ y) : symbolIndex M x ≠ symbolIndex M y :=
  fun eq => h (@address_injective Γ M.symbolEq x y M.symbols (M.allSymbols x) (M.allSymbols y) eq)

theorem legal_description (hs : M.states.length ≤ C) (ha : M.symbols.length ≤ C) :
    Legal C (describe M) :=
  ⟨state_lt M hs M.start, symbol_lt M ha M.blank,
   symbol_lt M ha (M.code false), symbol_lt M ha (M.code true),
   symbol_distinct M M.distinct, symbol_distinct M (M.nonblank false),
   symbol_distinct M (M.nonblank true)⟩

def stateOf (hs : M.states.length ≤ C) (q : Q) : Fin C :=
  ⟨stateIndex M q,state_lt M hs q⟩

def symbolOf (ha : M.symbols.length ≤ C) (a : Γ) : Fin C :=
  ⟨symbolIndex M a,symbol_lt M ha a⟩

def copied (hs : M.states.length ≤ C) (ha : M.symbols.length ≤ C) :=
  realize (legal_description M hs ha)

def rename {S T : Type} (f : Q → S) (g : Γ → T) (r : Instruction Q Γ) : Instruction S T :=
  ⟨f r.next,g r.write,r.move⟩

variable (hs : M.states.length ≤ C) (ha : M.symbols.length ≤ C)

theorem copy_letter (b : Bool) :
    (copied M hs ha).code b = symbolOf M ha (M.code b) :=
  Fin.ext (code_ok M b)

theorem copy_stop (q : Q) :
    (copied M hs ha).halted (stateOf M hs q) = M.halted q :=
  halted_ok M q

theorem copy_accept (q : Q) :
    (copied M hs ha).accept (stateOf M hs q) = M.accept q :=
  accept_ok M q

theorem copy_raw (q : Q) (a : Γ) :
    fitRule (stateOf M hs q) (symbolOf M ha a)
      ((describe M).rule (stateIndex M q) (symbolIndex M a)) =
    rename (stateOf M hs) (symbolOf M ha) (M.rule q a) :=
  (congrArg (fitRule (stateOf M hs q) (symbolOf M ha a)) (rule_ok M q a)).trans
    (fit_valid _ _ (stateOf M hs (M.rule q a).next) (symbolOf M ha (M.rule q a).write) _)

theorem copy_rule (q : Q) (a : Γ) :
    (copied M hs ha).rule (stateOf M hs q) (symbolOf M ha a) =
    rename (stateOf M hs) (symbolOf M ha) (M.rule q a) :=
  if yes : M.halted q = true then
    have stop := (halted_ok M q).trans yes
    (guard_stop (d := describe M) (stateOf M hs q) (symbolOf M ha a) stop).trans
      (congrArg (rename (stateOf M hs) (symbolOf M ha)) (M.absorbing q yes a)).symm
  else
    have go : (describe M).halted (stateIndex M q) ≠ true :=
      fun bad => yes ((halted_ok M q).symm.trans bad)
    (guard_step (d := describe M) (stateOf M hs q) (symbolOf M ha a) go).trans
      (copy_raw M hs ha q a)

end PNP.Pure.Tape.Roster

#print axioms PNP.Pure.Tape.Roster.address_lt
#print axioms PNP.Pure.Tape.Roster.address_injective
#print axioms PNP.Pure.Tape.Roster.state_lt
#print axioms PNP.Pure.Tape.Roster.symbol_lt
#print axioms PNP.Pure.Tape.Roster.symbol_distinct
#print axioms PNP.Pure.Tape.Roster.legal_description
#print axioms PNP.Pure.Tape.Roster.copy_letter
#print axioms PNP.Pure.Tape.Roster.copy_stop
#print axioms PNP.Pure.Tape.Roster.copy_accept
#print axioms PNP.Pure.Tape.Roster.copy_raw
#print axioms PNP.Pure.Tape.Roster.copy_rule
