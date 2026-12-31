import PNP.PureTriangleLift

/-!
# Two disjoint regions of a single encoded word

Write m = k+1. The intermediate word has length 36m. The first 18m
positions carry legal triples and the final 9m positions carry selected
column bits in reverse order. Only the first 9m positions may depend on
the row. The last application of encode multiplies these lengths by three.
-/

namespace PNP.Pure.Tape.Triangle

open PNP.Pure.Tape.Lift

variable {k n i j : Nat}

def N (k : Nat) := width (36*(k+1)) 0

def a (k : Nat) := 27*(k+1)

def J (k : Nat) := 54*(k+1)

theorem N_eq (k : Nat) : N k = 108*(k+1) := product 3 36 _

theorem a_positive (k : Nat) : 1 ≤ a k :=
  Nat.le_trans (Nat.zero_lt_succ _) (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ 26))

theorem J_positive (k : Nat) : 1 ≤ J k :=
  Nat.le_trans (Nat.zero_lt_succ _) (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ 53))

theorem endpoint (k : Nat) : a k + J k = 81*(k+1) := combined 27 54 _

theorem region (k : Nat) : a k + J k ≤ N k :=
  Nat.le_trans (Nat.le_of_eq (endpoint k))
    (Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 81 ≤ 108)) (Nat.le_of_eq (N_eq k).symm))

theorem third_bounds (i : Nat) : 3*Lift.index i ≤ i ∧ i < 3*(Lift.index i+1) := by
  obtain ⟨q,r,lt,eq⟩ := chunks 2 i
  change i = 3*q+r at eq
  rw [eq,(at_triple q r lt).1]
  exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left lt _⟩

theorem index_lt (h : i < 3*n) : Lift.index i < n :=
  Nat.lt_of_not_le fun high =>
    Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left _ high) (third_bounds i).1) h

theorem index_ge (h : 3*n ≤ i) : n ≤ Lift.index i :=
  Nat.le_of_not_lt fun low =>
    Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left 3 low) h) (third_bounds i).2

def parts (u : Bool) (v : Tag) : Nat → Tag
  | 0 => fixed u
  | 1 => v
  | _+2 => fixed false

def label (β : Bool) (x : Word k) (j : Nat) : Tag :=
  if h : Lift.index j < k then parts (x ⟨Lift.index j,h⟩) hole (slot j)
  else if Lift.index j = k then parts β (fixed β) (slot j) else fixed false

def rear (y : Word k) (d : Nat) : Bool :=
  if slot d = 0 then
    if slot (Lift.index d) = 2 then
      if h : Lift.index (Lift.index d) < k then !(y ⟨Lift.index (Lift.index d),h⟩) else false
    else false
  else false

def layout (β : Bool) (x y : Word k) (j : Nat) : Bool :=
  if j < 18*(k+1) then digit (label β x (Lift.index j)) (slot j)
  else if j < 27*(k+1) then false else rear y (minus (36*(k+1)) j)

def W (β : Bool) (x y : Word k) : Word (36*(k+1)) := takeWord (layout β x y) _

def U (β : Bool) (x y : Word k) : Word (N k) := encode (W β x y) 0

theorem outer_digit (β : Bool) (x y : Word k) (i : Fin (N k)) :
    U β x y i = digit (fixed (layout β x y (Lift.index i.val))) (slot i.val) :=
  have low : Lift.index i.val < 36*(k+1) := index_lt i.isLt
  have cell : symbol (W β x y) (Lift.index i.val) = fixed (layout β x y (Lift.index i.val)) :=
    dite_eq_left low
  congrArg (fun z => digit z (slot i.val)) cell

theorem without_column (β : Bool) (x y : Word k) (low : j < 27*(k+1)) :
    layout β x y j = layout β x x j := by
  unfold layout
  rw [ite_eq_left low,ite_eq_left low]

theorem without_row (β : Bool) (x y : Word k) (high : 9*(k+1) ≤ j) :
    layout β x y j = layout β y y j := by
  have low : k+1 ≤ Lift.index (Lift.index j) :=
    index_ge (index_ge (Nat.le_trans (Nat.le_of_eq (product 3 3 _)) high))
  have outside : ¬Lift.index (Lift.index j) < k := Nat.not_lt_of_ge (Nat.le_of_succ_le low)
  unfold layout label
  rw [dite_eq_right outside,dite_eq_right outside]

theorem left (β : Bool) (x y : Word k) (j : Nat) (hj : j < J k)
    (i : Fin (N k)) (hi : i.val < a k + j) : U β x y i = U β x x i := by
  have edge := Nat.lt_trans hi (Nat.add_lt_add_left hj (a k))
  have low : Lift.index i.val < 27*(k+1) :=
    index_lt (Nat.lt_of_lt_of_eq edge ((endpoint k).trans (product 3 27 _).symm))
  rw [outer_digit,outer_digit,without_column β x y low]

theorem right (β : Bool) (x y : Word k) (j : Nat) (_hj : j < J k)
    (i : Fin (N k)) (hi : a k + j ≤ i.val) : U β x y i = U β y y i := by
  have start : a k ≤ i.val := Nat.le_trans (Nat.le_add_right _ _) hi
  have high : 9*(k+1) ≤ Lift.index i.val :=
    index_ge (Nat.le_trans (Nat.le_of_eq (product 3 9 _)) start)
  rw [outer_digit,outer_digit,without_row β x y high]

end PNP.Pure.Tape.Triangle

#print axioms PNP.Pure.Tape.Triangle.N_eq
#print axioms PNP.Pure.Tape.Triangle.a_positive
#print axioms PNP.Pure.Tape.Triangle.J_positive
#print axioms PNP.Pure.Tape.Triangle.endpoint
#print axioms PNP.Pure.Tape.Triangle.region
#print axioms PNP.Pure.Tape.Triangle.third_bounds
#print axioms PNP.Pure.Tape.Triangle.index_lt
#print axioms PNP.Pure.Tape.Triangle.index_ge
#print axioms PNP.Pure.Tape.Triangle.outer_digit
#print axioms PNP.Pure.Tape.Triangle.without_column
#print axioms PNP.Pure.Tape.Triangle.without_row
#print axioms PNP.Pure.Tape.Triangle.left
#print axioms PNP.Pure.Tape.Triangle.right
