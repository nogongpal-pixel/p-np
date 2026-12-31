import PNP.PureWideRead

/-!
# The virtual ports of the original tableau checker

Every address uses the same read_form, including addresses outside
the intended header, source or certificate region.
-/

namespace PNP.Pure.Tape.Wide

open PNP.Pure.Tape.Universal PNP.Pure.Tape.Cursor

variable {A : Type} {C : Ctx A} {L K S R t q a u b w : A → Nat}
variable (l : Var C L) (k : Var C K)

include l k

theorem program_read (S : A → Nat) (r : Expr C R) (tag : Expr C t) (state : Expr C q)
    (sym : Expr C a) (next : Expr C u) (out : Expr C b) (dir : Expr C w) :
    Holds C (fun _ z x => (data (view z (L x) (K x)) (S x) (R x)).program
      (t x) (q x) (a x) (u x) (b x) (w x) = true) :=
  read_form l k (r.next.add (place_form r tag state sym next out dir))

theorem cert_read (R : A → Nat) (s : Expr C S) (tag : Expr C t) (state : Expr C q)
    (sym : Expr C a) (next : Expr C u) (out : Expr C b) (dir : Expr C w) :
    Holds C (fun _ z x => (data (view z (L x) (K x)) (S x) (R x)).cert
      (t x) (q x) (a x) (u x) (b x) (w x) = true) :=
  read_form l k (s.add (place_form s tag state sym next out dir))

theorem flag_read (S : A → Nat) (r : Expr C R) (tag : Nat) (i : Expr C q) :
    Holds C (fun _ z x => (data (view z (L x) (K x)) (S x) (R x)).flag tag (q x)) :=
  have zero := Cursor.number C 0
  program_read l k S r (Cursor.number C tag) i zero zero zero zero

theorem state_read (R : A → Nat) (s : Expr C S) (time : Expr C t) (i : Expr C q) :
    Holds C (fun _ z x => (data (view z (L x) (K x)) (S x) (R x)).state (t x) (q x)) :=
  have zero := Cursor.number C 0
  cert_read l k R s (Cursor.number C 1) time i zero zero zero

theorem head_read (R : A → Nat) (s : Expr C S) (time : Expr C t) (i : Expr C q) :
    Holds C (fun _ z x => (data (view z (L x) (K x)) (S x) (R x)).head (t x) (q x)) :=
  have zero := Cursor.number C 0
  cert_read l k R s (Cursor.number C 2) time i zero zero zero

theorem cell_read (R : A → Nat) (s : Expr C S) (time : Expr C t) (i : Expr C q)
    (sym : Expr C a) :
    Holds C (fun _ z x => (data (view z (L x) (K x)) (S x) (R x)).cell (t x) (q x) (a x)) :=
  have zero := Cursor.number C 0
  cert_read l k R s (Cursor.number C 3) time i sym zero zero

theorem guess_read (R : A → Nat) (s : Expr C S) (i : Expr C q) :
    Holds C (fun _ z x => (data (view z (L x) (K x)) (S x) (R x)).guess (q x) = true) :=
  have zero := Cursor.number C 0
  cert_read l k R s zero i zero zero zero zero

theorem input_read (S : A → Nat) (r : Expr C R) (i : Expr C q) :
    Holds C (fun _ z x => (data (view z (L x) (K x)) (S x) (R x)).input (q x) = true) :=
  read_form l k (slot_form r i 1)

theorem letter_read {y : ∀ m, Word m → A → Bool} (S : A → Nat) (r : Expr C R)
    (i : Expr C a) (read : Holds C (fun m z x => y m z x = true)) :
    Holds C (fun m z x => (data (view z (L x) (K x)) (S x) (R x)).letter (y m z x) (a x)) :=
  (read.falseBit.and (flag_read l k S r 2 i)).or (read.and (flag_read l k S r 3 i))

end PNP.Pure.Tape.Wide

#print axioms PNP.Pure.Tape.Wide.program_read
#print axioms PNP.Pure.Tape.Wide.cert_read
#print axioms PNP.Pure.Tape.Wide.flag_read
#print axioms PNP.Pure.Tape.Wide.state_read
#print axioms PNP.Pure.Tape.Wide.head_read
#print axioms PNP.Pure.Tape.Wide.cell_read
#print axioms PNP.Pure.Tape.Wide.guess_read
#print axioms PNP.Pure.Tape.Wide.input_read
#print axioms PNP.Pure.Tape.Wide.letter_read
