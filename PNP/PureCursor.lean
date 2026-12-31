import PNP.PureHead

/-!
# Finite instructions on bounded positions

Only finitely many constant addresses occur in a command. Every test
reads a single input position, and every motion saturates at the endpoints.
The until loop repeats the body as long as it returns false. Running
time counts primitive steps and one step for each control transfer.
-/

namespace PNP.Pure.Tape.Cursor

open Heads

abbrev Store := Nat → Nat

def write (s : Store) (i a : Nat) : Store :=
  fun j => if j = i then a else s j

inductive Cmd
  | test (i : Nat) (f : Bool → Option Bool → Bool)
  | move (i : Nat) (d : Move)
  | branch (c left right : Cmd)
  | untilTrue (body : Cmd)

variable {n : Nat}

def select : Bool → Cmd → Cmd → Cmd
  | true, l, _ => l
  | false, _, r => r

inductive Exec (x : Word n) : Cmd → Store → Store → Bool → Nat → Prop
  | test (i : Nat) (f : Bool → Option Bool → Bool) (s : Store) :
      Exec x (.test i f) s s (f (s i == 0) (look x (s i))) 1
  | move (i : Nat) (d : Move) (s : Store) :
      Exec x (.move i d) s (write s i (Heads.shift n (s i) d)) true 1
  | branch {c l r s u v b a t k} :
      Exec x c s u b t → Exec x (select b l r) u v a k →
      Exec x (.branch c l r) s v a (t+k+1)
  | done {c s u t} :
      Exec x c s u true t → Exec x (.untilTrue c) s u true (t+1)
  | more {c s u v t k} :
      Exec x c s u false t → Exec x (.untilTrue c) u v true k →
      Exec x (.untilTrue c) s v true (t+k+1)

def Computes (c : Cmd) (t : Nat → Nat) (F : Family) :=
  ∀ n (x : Word n), ∃ s b k, k ≤ t n ∧ Exec x c (fun _ => 0) s b k ∧ (F n x ↔ b = true)

theorem write_self (s : Store) (i a : Nat) : write s i a i = a :=
  ite_eq_left rfl

theorem write_ne (s : Store) (i a j : Nat) (h : j ≠ i) : write s i a j = s j :=
  ite_eq_right h

end PNP.Pure.Tape.Cursor

#print axioms PNP.Pure.Tape.Cursor.write_self
#print axioms PNP.Pure.Tape.Cursor.write_ne
