import PNP.PureHierarchyData

/-!
# Accessing the fixed prefix, actual input and run table
-/

namespace PNP.Pure.Tape.DiagonalTime

open Universal Cursor

variable {A : Type} {C : Ctx A} {n t q a u b w L R : A → Nat}

theorem program_form (L : A → Nat) (s : Expr C R) (_p : Expr C n) (tag : Expr C t)
    (h : Expr C q) (i : Expr C a) (j : Expr C u) (k : Expr C b) (l : Expr C w) :
    Holds C (fun _ x v =>
      (ports x (L v) (R v) (n v)).program (t v) (q v) (a v) (u v) (b v) (w v) = true) :=
  (s.next.add (place_form s tag h i j k l)).bit

theorem cert_form (R : A → Nat) (s : Expr C L) (p : Expr C n) (tag : Expr C t)
    (h : Expr C q) (i : Expr C a) (j : Expr C u) (k : Expr C b) (l : Expr C w) :
    Holds C (fun _ x v =>
      (ports x (L v) (R v) (n v)).cert (t v) (q v) (a v) (u v) (b v) (w v) = true) :=
  (p.add (place_form s tag h i j k l)).bit

theorem flag_form (L : A → Nat) (s : Expr C R) (p : Expr C n) (d : Nat) (i : Expr C q) :
    Holds C (fun _ x v => (ports x (L v) (R v) (n v)).flag d (q v)) :=
  program_form L s p (Cursor.number C d) i (Cursor.number C 0) (Cursor.number C 0) (Cursor.number C 0) (Cursor.number C 0)

theorem state_form (R : A → Nat) (s : Expr C L) (p : Expr C n) (h : Expr C t) (i : Expr C q) :
    Holds C (fun _ x v => (ports x (L v) (R v) (n v)).state (t v) (q v)) :=
  cert_form R s p (Cursor.number C 1) h i (Cursor.number C 0) (Cursor.number C 0) (Cursor.number C 0)

theorem head_form (R : A → Nat) (s : Expr C L) (p : Expr C n) (h : Expr C t) (i : Expr C q) :
    Holds C (fun _ x v => (ports x (L v) (R v) (n v)).head (t v) (q v)) :=
  cert_form R s p (Cursor.number C 2) h i (Cursor.number C 0) (Cursor.number C 0) (Cursor.number C 0)

theorem cell_form (R : A → Nat) (s : Expr C L) (p : Expr C n) (h : Expr C t)
    (i : Expr C q) (j : Expr C a) :
    Holds C (fun _ x v => (ports x (L v) (R v) (n v)).cell (t v) (q v) (a v)) :=
  cert_form R s p (Cursor.number C 3) h i j (Cursor.number C 0) (Cursor.number C 0)

theorem input_form (L R n : A → Nat) (h : Expr C t) :
    Holds C (fun _ x v => (ports x (L v) (R v) (n v)).input (t v) = true) :=
  h.bit

end PNP.Pure.Tape.DiagonalTime

#print axioms PNP.Pure.Tape.DiagonalTime.program_form
#print axioms PNP.Pure.Tape.DiagonalTime.cert_form
#print axioms PNP.Pure.Tape.DiagonalTime.flag_form
#print axioms PNP.Pure.Tape.DiagonalTime.state_form
#print axioms PNP.Pure.Tape.DiagonalTime.head_form
#print axioms PNP.Pure.Tape.DiagonalTime.cell_form
#print axioms PNP.Pure.Tape.DiagonalTime.input_form
