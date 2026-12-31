import PNP.PureGateBounds

/-!
# Local selector tests

Each active unary selector physically occupies an input bit. Its
predecessor therefore lies within the word even when the arithmetic
expression for the whole row span exceeds the input length.
-/

namespace PNP.Pure.Tape.TraceBound.Gate

open Cursor

theorem flag_bound {M n s i j d : Nat} {z : Word M} {b : Bool}
    (h : Flag n s (field z d) i b j) : j ≤ M := by
  have e : Lift.stream z (d + mark n s i b j) = true := h.2
  cases Nat.lt_or_ge (d + mark n s i b j) M with
  | inl a =>
    exact Nat.le_trans (mark_ge n s i b j)
      (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_lt a))
  | inr a =>
    unfold Lift.stream at e
    rw [dite_eq_right (Nat.not_lt_of_ge a)] at e
    exact (Bool.false_ne_true e).elim

variable {A : Type} {C : Ctx A} {d n s i j : A → Nat}

theorem tag_expr (a : Expr C n) (e : Expr C s) (h : Expr C i) (b : Bool) :
    Expr C (fun u => tag (n u) (s u) (i u) b) :=
  (h.mul (stride_expr a e)).add (Cursor.number C (lane b))

theorem mark_expr (a : Expr C n) (e : Expr C s) (h : Expr C i) (b : Bool) (v : Expr C j) :
    Expr C (fun u => mark (n u) (s u) (i u) b (j u)) :=
  (h.mul (stride_expr a e)).add
    ((v.next.mul (Cursor.number C 2)).add (Cursor.number C (lane b)))

theorem flag_holds (base : Expr C d) (a : Expr C n) (e : Expr C s)
    (h : Expr C i) (b : Bool) (v : Var C j) :
    Holds C (fun _ z u => Flag (n u) (s u) (field z (d u)) (i u) b (j u)) := by
  have lt : Holds C (fun _ _ u => j u < slot (n u) (i u)) :=
    ((slot_expr a h).le v).not.congr (fun _ _ _ => ⟨Nat.not_le_of_lt, Nat.lt_of_not_ge⟩)
  exact lt.and (base.add (mark_expr a e h b v.expr)).bit

theorem every_flag {B : ∀ m, Word m → A → Nat → Prop}
    (base : Expr C d) (a : Expr C n) (e : Expr C s) (h : Expr C i) (b : Bool)
    (p : Holds C.more (fun m z u => B m z u.1 u.2)) :
    Holds C (fun m z u =>
      ∀ j, Flag (n u) (s u) (field z (d u)) (i u) b j → B m z u j) := by
  have f := flag_holds base.prev a.prev e.prev h.prev b (current C)
  have chk := every_pos (C := C)
    (B := fun m z u j => Flag (n u) (s u) (field z (d u)) (i u) b j → B m z u j)
    (f.imp p)
  exact chk.congr fun _ _ _ =>
    ⟨fun all j _ hj => all j hj, fun all j hj => all j (flag_bound hj) hj⟩

theorem single_holds (base : Expr C d) (a : Expr C n) (e : Expr C s)
    (h : Expr C i) (b : Bool) (v : Var C j) :
    Holds C (fun _ z u => Single (n u) (s u) (field z (d u)) (i u) b (j u)) :=
  (flag_holds base a e h b v).and
    (every_flag (B := fun _ _ u k => k = j u) base a e h b ((current C).eq v.prev))

theorem has_holds (base : Expr C d) (a : Expr C n) (e : Expr C s)
    (h : Expr C i) (b : Bool) :
    Holds C (fun _ z u => ∃ j, Single (n u) (s u) (field z (d u)) (i u) b j) := by
  have chk := some_pos (C := C)
    (B := fun _ z u j => Single (n u) (s u) (field z (d u)) (i u) b j)
    (single_holds base.prev a.prev e.prev h.prev b (current C))
  apply chk.congr
  intro _ _ _
  constructor
  · rintro ⟨j, p⟩
    exact ⟨j, flag_bound p.1, p⟩
  · rintro ⟨j, _, p⟩
    exact ⟨j, p⟩

theorem valid_holds (base : Expr C d) (a : Var C n) (e : Var C s) :
    Holds C (fun _ z u => Valid z (d u) (n u) (s u)) :=
  e.upTo (B := fun _ z u k =>
    (∃ j, Single (n u) (s u) (field z (d u)) k false j) ∧
    (∃ j, Single (n u) (s u) (field z (d u)) k true j))
    ((has_holds base.prev a.prev.expr e.prev.expr (current C).expr false).and
      (has_holds base.prev a.prev.expr e.prev.expr (current C).expr true))

end PNP.Pure.Tape.TraceBound.Gate

#print axioms PNP.Pure.Tape.TraceBound.Gate.flag_bound
#print axioms PNP.Pure.Tape.TraceBound.Gate.tag_expr
#print axioms PNP.Pure.Tape.TraceBound.Gate.mark_expr
#print axioms PNP.Pure.Tape.TraceBound.Gate.flag_holds
#print axioms PNP.Pure.Tape.TraceBound.Gate.every_flag
#print axioms PNP.Pure.Tape.TraceBound.Gate.single_holds
#print axioms PNP.Pure.Tape.TraceBound.Gate.has_holds
#print axioms PNP.Pure.Tape.TraceBound.Gate.valid_holds
