import PNP.PureGapWitness

/-!
# A finite header for the verifier table

There are six tables on five coordinates with values at most R.
The first R ones and one following zero specify R.
-/

namespace PNP.Pure.Tape.Universal

open PNP.Pure.Tape.Index

def put (R i j : Nat) := i * (R+1) + j

def place (R t q a u b w : Nat) :=
  put R (put R (put R (put R (put R t q) a) u) b) w

def headSize (R : Nat) := R+1+place R 6 0 0 0 0 0

def spot (R t q a u b w : Nat) := R+1+place R t q a u b w

def content (d : Description) (t q a u b w : Nat) : Bool :=
  match t with
  | 0 => q == d.start
  | 1 => q == d.blank
  | 2 => q == d.zero
  | 3 => q == d.one
  | 4 => d.accept q
  | _ => let z := d.rule q a
         (u == z.next) && (b == z.write) && (w == direction z.move)

theorem head_long (R : Nat) : R+1 ≤ headSize R :=
  Nat.le_add_right _ _

end PNP.Pure.Tape.Universal

#print axioms PNP.Pure.Tape.Universal.head_long
