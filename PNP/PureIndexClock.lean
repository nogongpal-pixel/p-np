import PNP.PureIndexPair

/-!
# Polynomial clocks and certificate lengths

A depth bound makes evaluation total on every code. The constant zero
is used at exhausted depth. Above the needed depth, our encoding recovers
the polynomial expression as a function by congruence of constructors.
No function extensionality principle is needed.
-/

namespace PNP.Pure.Tape.Index

def combinePoly : Bool → (Nat → Nat) → (Nat → Nat) → (Nat → Nat)
  | false, p, q => fun n => p n + q n
  | true, p, q => fun n => p n * q n

def node (prev : Nat → Nat → Nat) : Nat → Nat → (Nat → Nat)
  | 0, c => fun _ => c
  | 1, _ => fun n => n
  | t+2, c => withPair c fun u v => combinePoly (readBit t) (prev u) (prev v)

def expression : Nat → Nat → (Nat → Nat)
  | 0, _ => fun _ => 0
  | d+1, c => withPair c (node (expression d))

def clock (i : Nat) : Nat → Nat := withPair i expression

theorem combined_poly {p q : Nat → Nat} (hp : Poly p) (hq : Poly q) :
    ∀ b, Poly (combinePoly b p q)
  | false => hp.add hq
  | true => hp.mul hq

theorem node_poly {prev : Nat → Nat → Nat} (h : ∀ i, Poly (prev i)) :
    ∀ t c, Poly (node prev t c)
  | 0, c => .constant c
  | 1, _ => .variableN
  | t+2, c => combined_poly (h (unpack c).1) (h (unpack c).2) (readBit t)

theorem expression_poly : ∀ d c, Poly (expression d c)
  | 0, _ => .constant 0
  | d+1, c => node_poly (expression_poly d) (unpack c).1 (unpack c).2

theorem clock_poly (i : Nat) : Poly (clock i) :=
  expression_poly (unpack i).1 (unpack i).2

def Encoded (p : Nat → Nat) :=
  ∃ d c : Nat, ∀ t, d ≤ t → expression t c = p

theorem constant_code (a : Nat) : Encoded (fun _ => a) :=
  ⟨1,pack 0 a,fun
    | 0, bad => False.elim (Nat.not_lt_zero _ bad)
    | d+1, _ => with_pack 0 a (node (expression d))⟩

theorem variable_code : Encoded (fun n => n) :=
  ⟨1,pack 1 0,fun
    | 0, bad => False.elim (Nat.not_lt_zero _ bad)
    | d+1, _ => with_pack 1 0 (node (expression d))⟩

def binary (b : Bool) (u v : Nat) : Nat := pack (bit b + 2) (pack u v)

theorem binary_value (d u v : Nat) (b : Bool) :
    expression (d+1) (binary b u v) = combinePoly b (expression d u) (expression d v) :=
  (with_pack _ _ (node (expression d))).trans <|
    (with_pack u v (fun i j => combinePoly (readBit (bit b)) (expression d i) (expression d j))).trans <|
      congrArg (fun op => combinePoly op (expression d u) (expression d v)) (read_bit b)

theorem binary_code {p q : Nat → Nat} (b : Bool) (hp : Encoded p) (hq : Encoded q) :
    Encoded (combinePoly b p q) :=
  hp.elim fun d hd => hd.elim fun u left =>
  hq.elim fun e he => he.elim fun v right =>
    ⟨d+e+1,binary b u v,fun
      | 0, bad => False.elim (Nat.not_lt_zero _ bad)
      | t+1, high =>
        have le := Nat.le_of_succ_le_succ high
        have a := left t (Nat.le_trans (Nat.le_add_right _ _) le)
        have c := right t (Nat.le_trans (Nat.le_add_left _ _) le)
        (binary_value _ _ _ _).trans (congr (congrArg (combinePoly b) a) c)⟩

theorem encoded_poly {p : Nat → Nat} (h : Poly p) : Encoded p :=
  Poly.rec (motive := fun q _ => Encoded q) constant_code variable_code
    (fun _ _ => binary_code false) (fun _ _ => binary_code true) h

theorem clock_complete {p : Nat → Nat} (h : Poly p) : ∃ i, clock i = p :=
  (encoded_poly h).elim fun d hd => hd.elim fun c ok =>
    ⟨pack d c, (with_pack d c expression).trans (ok d (Nat.le_refl _))⟩

end PNP.Pure.Tape.Index

#print axioms PNP.Pure.Tape.Index.combined_poly
#print axioms PNP.Pure.Tape.Index.node_poly
#print axioms PNP.Pure.Tape.Index.expression_poly
#print axioms PNP.Pure.Tape.Index.clock_poly
#print axioms PNP.Pure.Tape.Index.constant_code
#print axioms PNP.Pure.Tape.Index.variable_code
#print axioms PNP.Pure.Tape.Index.binary_value
#print axioms PNP.Pure.Tape.Index.binary_code
#print axioms PNP.Pure.Tape.Index.encoded_poly
#print axioms PNP.Pure.Tape.Index.clock_complete
