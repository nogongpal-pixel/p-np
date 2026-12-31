import PNP.PurePadStep

/-!
# A prefix of marked cells

Each cell retains either its input bit or its blank status. Within a
marked prefix the initial symbol is specified separately for each of
those three cases. A prefix of length n + p(n) can therefore represent
the usual n input bits followed by p(n) copies of an arbitrary symbol.
-/

namespace PNP.Pure.Tape.Pad.Prefix

variable {Q Γ : Type} {n m i : Nat} {p t : Nat → Nat} {F : Family}

def letter (x : Word n) (i : Nat) : Option Bool :=
  if h : i < n then some (x ⟨i,h⟩) else none

def plain (M : Machine Q Γ) : Option Bool → Γ
  | none => M.blank
  | some b => M.code b

def row (M : Machine Q Γ) (mark : Option Bool → Γ) (x : Word n) (m i : Nat) : Γ :=
  if i < m then mark (letter x i) else plain M (letter x i)

def seed (M : Machine Q Γ) (mark : Option Bool → Γ) (x : Word n) (m : Nat) : Config Q Γ :=
  ⟨M.start,0,row M mark x m⟩

def Seeded (M : Machine Q Γ) (mark : Option Bool → Γ)
    (p t : Nat → Nat) (F : Family) :=
  ∀ n (x : Word n), Outcome M (march M (seed M mark x (p n)) (t n)) (F n x)

def Ready (p : Nat → Nat) :=
  Poly p ∧ ∀ {Q Γ : Type} (M : Machine Q Γ) (mark : Option Bool → Γ)
    {t : Nat → Nat} {F : Family}, Poly t → Seeded M mark p t F → InP F

def padded (M : Machine Q Γ) (fill : Γ) : Option Bool → Γ
  | none => fill
  | some b => M.code b

theorem letter_in (x : Word n) (h : i < n) :
    letter x i = some (x ⟨i,h⟩) := dite_eq_left h

theorem letter_out (x : Word n) (h : n ≤ i) :
    letter x i = none := dite_eq_right (Nat.not_lt_of_ge h)

theorem letter_plain (M : Machine Q Γ) (x : Word n) (i : Nat) :
    plain M (letter x i) = (M.load x).cells i :=
  if h : i < n then
    (congrArg (plain M) (letter_in x h)).trans
      (show (M.load x).cells i = M.code (x ⟨i,h⟩) from dite_eq_left h).symm
  else
    (congrArg (plain M) (letter_out x (Nat.le_of_not_lt h))).trans
      (show (M.load x).cells i = M.blank from dite_eq_right h).symm

theorem zero_ready : Ready (fun _ => 0) :=
  ⟨Poly.constant 0, fun {_ _} M mark {t F} clock ok =>
    ⟨_,_,M,t,clock,fun n x =>
      have initial : Shadow id id (M.load x) (seed M mark x 0) :=
        ⟨rfl,rfl,fun j =>
          (letter_plain M x j).symm.trans
            (show row M mark x 0 j = plain M (letter x j) from
              ite_eq_right (Nat.not_lt_zero _)).symm⟩
      have out := same_result initial (ok n x)
      have done := (congrArg (fun z => Outcome M z (F n x)) (march_load M x (t n))).mp out
      done⟩⟩

theorem padded_cell (M : Machine Q Γ) (fill : Γ) (x : Word n) (m i : Nat) :
    row M (padded M fill) x (n+m) i = (start M fill x m).cells i :=
  if h : i < n then
    (show row M (padded M fill) x (n+m) i = padded M fill (letter x i) from
      ite_eq_left (Nat.lt_add_right m h)).trans
      ((congrArg (padded M fill) (letter_in x h)).trans
        (show (start M fill x m).cells i = M.code (x ⟨i,h⟩) from dite_eq_left h).symm)
  else
    have outside := letter_out x (Nat.le_of_not_lt h)
    have initial : (start M fill x m).cells i = if i < n+m then fill else M.blank :=
      dite_eq_right h
    if lt : i < n+m then
      (show row M (padded M fill) x (n+m) i = padded M fill (letter x i) from
        ite_eq_left lt).trans
        ((congrArg (padded M fill) outside).trans (initial.trans (ite_eq_left lt)).symm)
    else
      (show row M (padded M fill) x (n+m) i = plain M (letter x i) from
        ite_eq_right lt).trans
        ((congrArg (plain M) outside).trans (initial.trans (ite_eq_right lt)).symm)

theorem padded_seed (M : Machine Q Γ) (fill : Γ) (ok : Works M fill p t F) :
    Seeded M (padded M fill) (fun n => n + p n) t F :=
  fun n x => same_result (M := M) (b := start M fill x (p n)) (t := t n)
    ⟨rfl,rfl,padded_cell M fill x (p n)⟩ (ok n x)

end PNP.Pure.Tape.Pad.Prefix

#print axioms PNP.Pure.Tape.Pad.Prefix.letter_in
#print axioms PNP.Pure.Tape.Pad.Prefix.letter_out
#print axioms PNP.Pure.Tape.Pad.Prefix.letter_plain
#print axioms PNP.Pure.Tape.Pad.Prefix.zero_ready
#print axioms PNP.Pure.Tape.Pad.Prefix.padded_cell
#print axioms PNP.Pure.Tape.Pad.Prefix.padded_seed
