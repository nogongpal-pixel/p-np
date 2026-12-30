import PNP.PureLiftOrder

/-!
# The word and certificate projections

A binary input bit is encoded in one of two legal triples. A third
legal triple reserves space for one bit of the original certificate.
The original verification predicate is used only after preparation.
-/

namespace PNP.Pure.Tape.Lift

variable {n m i j : Nat}

def index : Nat → Nat
  | 0 | 1 | 2 => 0
  | j+3 => index j + 1

def slot : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | j+3 => slot j

theorem index_mul (i : Nat) : index (3*i) = i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg Nat.succ ih

theorem at_triple (i r : Nat) (h : r < 3) :
    index (3*i+r) = i ∧ slot (3*i+r) = r := by
  induction i with
  | zero =>
    match r with
    | 0 | 1 | 2 => exact ⟨rfl, rfl⟩
    | _+3 => exact False.elim (Nat.not_le_of_lt h (Nat.le_add_left _ _))
  | succ i ih =>
    have move : 3*(i+1)+r = 3*i+r+3 := Nat.add_right_comm _ _ _
    rw [move]
    exact ⟨congrArg Nat.succ ih.1, ih.2⟩

def fixed (b : Bool) : Tag := (!b,b,false)

def hole : Tag := (false,false,true)

def symbol (x : Word n) (i : Nat) : Tag :=
  if h : i < n then fixed (x ⟨i,h⟩) else hole

def digit (t : Tag) : Nat → Bool
  | 0 => t.1
  | 1 => t.2.1
  | _+2 => t.2.2

def line (x : Word n) (j : Nat) := digit (symbol x (index j)) (slot j)

def width (n m : Nat) := 3*(n+m)

def encode (x : Word n) (m : Nat) : Word (width n m) := takeWord (line x) _

theorem width_ge (n m : Nat) : n ≤ width n m :=
  Nat.le_trans (Nat.le_add_right _ _) <|
    Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ (by decide : 1 ≤ 3))

theorem at_digit (x : Word n) (i r : Nat) (h : r < 3) :
    line x (3*i+r) = digit (symbol x i) r := by
  have coord := at_triple i r h
  unfold line
  rw [coord.1, coord.2]

theorem at_label (x : Word n) (i : Nat) : tag (line x) (3*i) = symbol x i := by
  change (line x (3*i+0),line x (3*i+1),line x (3*i+2)) = _
  rw [at_digit _ _ 0 (by decide), at_digit _ _ 1 (by decide), at_digit _ _ 2 (by decide)]
  rfl

theorem cut_tag (u : Stream) (h : j+2 < m) :
    tag (stream (takeWord u m)) j = tag u j :=
  tag_congr (in_word _ (Nat.le_of_succ_le (Nat.le_of_succ_le h)))
    (in_word _ (Nat.le_of_succ_le h)) (in_word _ h)

theorem read_label (x : Word n) (y : Word (width n m)) (h : i < n+m) :
    tag (stream (append (encode x m) y)) (3*i) = symbol x i :=
  have le := full_tag (Nat.le_refl _) h
  (tag_left _ _ le).trans <| (cut_tag _ le).trans (at_label x i)

theorem symbol_ok (x : Word n) (i : Nat) : valid (symbol x i) = true := by
  unfold symbol
  by_cases h : i < n
  · rw [dite_eq_left h]
    cases x ⟨i,h⟩ <;> rfl
  · rw [dite_eq_right h]
    rfl

theorem fixed_read (a b : Bool) : select (fixed a) b = a := by
  cases a <;> rfl

theorem hole_read (b : Bool) : select hole b = b := by cases b <;> rfl

def project (y : Word (width n m)) : Word m :=
  fun j => stream y (minus (width n m) (3*(n+j.val+1)))

def supply (n : Nat) (z : Word m) : Word (width n m) :=
  fun i => stream z (minus m (index i.val + 1))

theorem locate (n : Nat) (h : j < m) :
    ∃ r, minus (width n m) (3*(n+j+1)) = 3*r ∧ minus m (r+1) = j := by
  obtain ⟨r,len⟩ := difference h
  have all : width n m = 3*(n+j+1)+3*r :=
    (congrArg (fun a => 3*(n+a)) len).trans <|
      (congrArg (3*·) (Nat.add_assoc _ _ _).symm).trans (Nat.mul_add _ _ _)
  have split : m = j+(r+1) := len.trans (Nat.succ_add _ _)
  exact ⟨r,(congrArg (fun v => minus v (3*(n+j+1))) all).trans (minus_left _ _),
    (congrArg (fun v => minus v (r+1)) split).trans (minus_right _ _)⟩

theorem onto (n : Nat) (z : Word m) : Same (project (supply n z)) z := by
  intro j
  have h := Nat.add_lt_add_left j.isLt n
  have bound := (in_cert (width n m) (3*(n+j.val+1)) (Nat.zero_lt_succ _)
    (Nat.mul_le_mul_left 3 h)).1
  obtain ⟨r,value,rev⟩ := locate n j.isLt
  unfold project
  rw [in_word _ bound]
  unfold supply
  change stream z (minus m (index (minus (width n m) (3*(n+j.val+1))) + 1)) = z j
  rw [value, index_mul, rev]
  exact in_word z j.isLt

end PNP.Pure.Tape.Lift

#print axioms PNP.Pure.Tape.Lift.at_triple
#print axioms PNP.Pure.Tape.Lift.width_ge
#print axioms PNP.Pure.Tape.Lift.read_label
#print axioms PNP.Pure.Tape.Lift.symbol_ok
#print axioms PNP.Pure.Tape.Lift.locate
#print axioms PNP.Pure.Tape.Lift.onto
