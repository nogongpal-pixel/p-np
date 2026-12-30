import PNP.PureWords

/-!
# Natural number codes for pairs and finite tables

Traverse the diagonals of the natural number grid. We only need to
decode pairs we have encoded. Tables use nested pairs and return zero
beyond the encoded entries. Addressing a list uses its first matching
element, so repeated entries in a machine's alphabet are harmless.
-/

namespace PNP.Pure.Tape.Index

def diagonal : Nat → Nat
  | 0 => 0
  | s+1 => diagonal s + s + 1

def following : Nat × Nat → Nat × Nat
  | (0,y) => (y+1,0)
  | (x+1,y) => (x,y+1)

def unpack : Nat → Nat × Nat
  | 0 => (0,0)
  | t+1 => following (unpack t)

def pack (x y : Nat) : Nat := diagonal (x+y) + y

theorem along {t s : Nat} (start : unpack t = (s,0)) :
    ∀ x y, x+y = s → unpack (t+y) = (x,y)
  | _, 0, h => start.trans (congrArg (fun z => (z,0)) h.symm)
  | x, y+1, h =>
    congrArg following (along start (x+1) y ((Nat.succ_add _ _).trans h))

theorem begin_row : ∀ s, unpack (diagonal s) = (s,0)
  | 0 => rfl
  | s+1 => congrArg following (along (begin_row s) 0 s (Nat.zero_add s))

theorem unpack_pack (x y : Nat) : unpack (pack x y) = (x,y) :=
  along (begin_row (x+y)) x y rfl

def withPair {A : Type} (c : Nat) (f : Nat → Nat → A) : A :=
  f (unpack c).1 (unpack c).2

theorem with_pack {A : Type} (x y : Nat) (f : Nat → Nat → A) :
    withPair (pack x y) f = f x y :=
  congrArg (fun z : Nat × Nat => f z.1 z.2) (unpack_pack x y)

def readBit : Nat → Bool
  | 0 => false
  | _+1 => true

theorem read_bit : ∀ b, readBit (bit b) = b
  | false | true => rfl

def field : Nat → Nat → Nat
  | c, 0 => (unpack c).1
  | c, i+1 => field (unpack c).2 i

theorem field_head (a t : Nat) : field (pack a t) 0 = a :=
  congrArg Prod.fst (unpack_pack a t)

theorem field_next (a t i : Nat) : field (pack a t) (i+1) = field t i :=
  congrArg (fun p : Nat × Nat => field p.2 i) (unpack_pack a t)

variable {A : Type}

def table (f : A → Nat) : List A → Nat
  | [] => 0
  | y::ys => pack (f y) (table f ys)

def address [DecidableEq A] (x : A) : List A → Nat
  | [] => 0
  | y::ys => if x = y then 0 else address x ys + 1

theorem in_tail {x y : A} {l : List A} (mem : x ∈ y :: l) (diff : x ≠ y) : x ∈ l :=
  match mem with
  | .head _ => False.elim (diff rfl)
  | .tail _ prev => prev

theorem field_table [DecidableEq A] (f : A → Nat) (x : A) :
    ∀ l : List A, x ∈ l → field (table f l) (address x l) = f x
  | [], bad => nomatch bad
  | y::ys, mem =>
    match decEq x y with
    | .isTrue eq =>
      have first : address x (y::ys) = 0 := ite_eq_left eq
      (congrArg (field (table f (y::ys))) first).trans <|
        (field_head _ _).trans (congrArg f eq.symm)
    | .isFalse ne =>
      have rest : address x (y::ys) = address x ys + 1 := ite_eq_right ne
      (congrArg (field (table f (y::ys))) rest).trans <|
        (field_next _ _ _).trans (field_table f x ys (in_tail mem ne))

end PNP.Pure.Tape.Index

#print axioms PNP.Pure.Tape.Index.along
#print axioms PNP.Pure.Tape.Index.begin_row
#print axioms PNP.Pure.Tape.Index.unpack_pack
#print axioms PNP.Pure.Tape.Index.with_pack
#print axioms PNP.Pure.Tape.Index.read_bit
#print axioms PNP.Pure.Tape.Index.field_head
#print axioms PNP.Pure.Tape.Index.field_next
#print axioms PNP.Pure.Tape.Index.in_tail
#print axioms PNP.Pure.Tape.Index.field_table
