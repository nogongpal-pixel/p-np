import PNP.PureContextVar
import PNP.PureUniversalTable

/-!
# Reading a single encoded fact

All addresses are arithmetic expressions in the exposed positions.
A read beyond the end yields false, including on malformed inputs.
-/

namespace PNP.Pure.Tape.Universal

open Cursor

variable {A : Type} {C : Ctx A} {r t q a u b w L R : A → Nat}

theorem put_form (r' : Expr C r) (i : Expr C t) (j : Expr C q) :
    Expr C (fun v => put (r v) (t v) (q v)) :=
  (i.mul r'.next).add j

theorem place_form (s : Expr C r) (tag : Expr C t) (h : Expr C q) (i : Expr C a)
    (j : Expr C u) (k : Expr C b) (l : Expr C w) :
    Expr C (fun v => place (r v) (t v) (q v) (a v) (u v) (b v) (w v)) :=
  put_form s (put_form s (put_form s (put_form s (put_form s tag h) i) j) k) l

theorem size_form (s : Expr C r) :
    Expr C (fun v => certSize (r v)) :=
  place_form s (Cursor.number C 6) (Cursor.number C 0) (Cursor.number C 0) (Cursor.number C 0) (Cursor.number C 0) (Cursor.number C 0)

theorem header_form (s : Expr C r) :
    Expr C (fun v => headSize (r v)) := s.next.add (size_form s)

theorem slot_form (s : Expr C r) (z : Expr C q) (d : Nat) :
    Expr C (fun v => headSize (r v) + (3*q v+d)) :=
  (header_form s).add (((Cursor.number C 3).mul z).add (Cursor.number C d))

theorem program_form (L : A → Nat) (s : Expr C R) (tag : Expr C t)
    (h : Expr C q) (i : Expr C a) (j : Expr C u) (k : Expr C b) (l : Expr C w) :
    Holds C (fun _ x v =>
      (data x (L v) (R v)).program (t v) (q v) (a v) (u v) (b v) (w v) = true) :=
  (s.next.add (place_form s tag h i j k l)).bit

theorem cert_form (R : A → Nat) (s : Expr C L) (tag : Expr C t)
    (h : Expr C q) (i : Expr C a) (j : Expr C u) (k : Expr C b) (l : Expr C w) :
    Holds C (fun _ x v =>
      (data x (L v) (R v)).cert (t v) (q v) (a v) (u v) (b v) (w v) = true) :=
  (s.add (place_form s tag h i j k l)).bit

theorem flag_form (L : A → Nat) (s : Expr C R) (d : Nat) (i : Expr C q) :
    Holds C (fun _ x v => (data x (L v) (R v)).flag d (q v)) :=
  program_form L s (Cursor.number C d) i (Cursor.number C 0) (Cursor.number C 0) (Cursor.number C 0) (Cursor.number C 0)

theorem state_form (R : A → Nat) (s : Expr C L) (h : Expr C t) (i : Expr C q) :
    Holds C (fun _ x v => (data x (L v) (R v)).state (t v) (q v)) :=
  cert_form R s (Cursor.number C 1) h i (Cursor.number C 0) (Cursor.number C 0) (Cursor.number C 0)

theorem head_form (R : A → Nat) (s : Expr C L) (h : Expr C t) (i : Expr C q) :
    Holds C (fun _ x v => (data x (L v) (R v)).head (t v) (q v)) :=
  cert_form R s (Cursor.number C 2) h i (Cursor.number C 0) (Cursor.number C 0) (Cursor.number C 0)

theorem cell_form (R : A → Nat) (s : Expr C L) (h : Expr C t)
    (i : Expr C q) (j : Expr C a) :
    Holds C (fun _ x v => (data x (L v) (R v)).cell (t v) (q v) (a v)) :=
  cert_form R s (Cursor.number C 3) h i j (Cursor.number C 0) (Cursor.number C 0)

theorem guess_form (R : A → Nat) (s : Expr C L) (h : Expr C t) :
    Holds C (fun _ x v => (data x (L v) (R v)).guess (t v) = true) :=
  cert_form R s (Cursor.number C 0) h (Cursor.number C 0) (Cursor.number C 0) (Cursor.number C 0) (Cursor.number C 0)

theorem input_form (L : A → Nat) (s : Expr C R) (h : Expr C t) :
    Holds C (fun _ x v => (data x (L v) (R v)).input (t v) = true) :=
  (slot_form s h 1).bit

end PNP.Pure.Tape.Universal

#print axioms PNP.Pure.Tape.Universal.put_form
#print axioms PNP.Pure.Tape.Universal.place_form
#print axioms PNP.Pure.Tape.Universal.size_form
#print axioms PNP.Pure.Tape.Universal.header_form
#print axioms PNP.Pure.Tape.Universal.slot_form
#print axioms PNP.Pure.Tape.Universal.program_form
#print axioms PNP.Pure.Tape.Universal.cert_form
#print axioms PNP.Pure.Tape.Universal.flag_form
#print axioms PNP.Pure.Tape.Universal.state_form
#print axioms PNP.Pure.Tape.Universal.head_form
#print axioms PNP.Pure.Tape.Universal.cell_form
#print axioms PNP.Pure.Tape.Universal.guess_form
#print axioms PNP.Pure.Tape.Universal.input_form
