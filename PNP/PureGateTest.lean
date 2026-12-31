import PNP.PureGateLocal

/-!
# Local row equations as cursor checks

A local implication ranges over the active sources of each instruction.
Existence and uniqueness of those sources are tested separately by Valid.
-/

namespace PNP.Pure.Tape.TraceBound.Gate

open Cursor

theorem bit_same (a b : Bool) : a = b ↔ (a = true ↔ b = true) := by
  constructor
  · intro h
    rw [h]
  · intro h
    cases a with
    | true => exact (h.mp rfl).symm
    | false =>
      cases b with
      | true => exact (Bool.false_ne_true (h.mpr rfl)).elim
      | false => rfl

theorem bit_and (a b : Bool) : (a && b) = true ↔ a = true ∧ b = true := by
  cases a with
  | true => exact ⟨fun e => ⟨rfl, e⟩, And.right⟩
  | false => exact ⟨fun e => (Bool.false_ne_true e).elim, fun h => h.1⟩

theorem bit_or (a b : Bool) : (a || b) = true ↔ a = true ∨ b = true := by
  cases a with
  | true => exact ⟨fun _ => .inl rfl, fun _ => rfl⟩
  | false => exact ⟨Or.inr, fun h => h.elim (fun e => (Bool.false_ne_true e).elim) id⟩

theorem bit_not (a : Bool) : (!a) = true ↔ a = false := by
  cases a with
  | true => exact ⟨fun e => e.symm, fun e => e.symm⟩
  | false => exact ⟨fun _ => rfl, fun _ => rfl⟩

theorem bit_mux (g a b : Bool) :
    (if g then a else b) = true ↔ (g = true ∧ a = true) ∨ (g = false ∧ b = true) := by
  cases g with
  | true =>
    exact ⟨fun e => .inl ⟨rfl, e⟩,
      fun h => h.elim And.right (fun k => (Bool.false_ne_true k.1.symm).elim)⟩
  | false =>
    exact ⟨fun e => .inr ⟨rfl, e⟩,
      fun h => h.elim (fun k => (Bool.false_ne_true k.1).elim) And.right⟩

variable {A : Type} {C : Ctx A} {f g o a b : ∀ m, Word m → A → Bool}

theorem mux_holds (flag : Holds C (fun m z u => g m z u = true))
    (yes : Holds C (fun m z u => a m z u = true))
    (no : Holds C (fun m z u => b m z u = true)) :
    Holds C (fun m z u => (if g m z u then a m z u else b m z u) = true) :=
  ((flag.and yes).or (flag.falseBit.and no)).congr (fun _ _ _ => bit_mux _ _ _)

theorem logic_holds (flag : Holds C (fun m z u => g m z u = true))
    (op : Holds C (fun m z u => o m z u = true))
    (x : Holds C (fun m z u => a m z u = true))
    (y : Holds C (fun m z u => b m z u = true)) :
    Holds C (fun m z u => logic (g m z u) (o m z u) (a m z u) (b m z u) = true) := by
  have both : Holds C (fun m z u => (a m z u && b m z u) = true) :=
    (x.and y).congr (fun _ _ _ => bit_and _ _)
  have either : Holds C (fun m z u => (a m z u || b m z u) = true) :=
    (x.or y).congr (fun _ _ _ => bit_or _ _)
  have inv : Holds C (fun m z u => (!(a m z u)) = true) :=
    x.falseBit.congr (fun _ _ _ => bit_not _)
  exact mux_holds flag (mux_holds op either both) inv

theorem same_holds (lhs : Holds C (fun m z u => f m z u = true))
    (rhs : Holds C (fun m z u => g m z u = true)) :
    Holds C (fun m z u => f m z u = g m z u) :=
  (lhs.iff rhs).congr (fun _ _ _ => bit_same _ _)

variable {d n s r i j k : A → Nat}

def Test (n s : Nat) (T v : Bits) (i j k : Nat) :=
  v (slot n i) = logic (T (tag n s i false)) (T (tag n s i true)) (v j) (v k)

def Step (n s : Nat) (T v : Bits) (i : Nat) :=
  ∀ j, Flag n s T i false j → ∀ k, Flag n s T i true k → Test n s T v i j k

theorem test_holds (base : Expr C d) (hn : Expr C n) (hs : Expr C s)
    (row : Expr C r) (hi : Expr C i) (hj : Expr C j) (hk : Expr C k) :
    Holds C (fun _ z u => Test (n u) (s u) (field z (d u)) (field z (r u)) (i u) (j u) (k u)) :=
  same_holds (row.add (slot_expr hn hi)).bit
    (logic_holds (base.add (tag_expr hn hs hi false)).bit
      (base.add (tag_expr hn hs hi true)).bit (row.add hj).bit (row.add hk).bit)

theorem step_holds (base : Expr C d) (hn : Expr C n) (hs : Expr C s)
    (row : Expr C r) (hi : Expr C i) :
    Holds C (fun _ z u => Step (n u) (s u) (field z (d u)) (field z (r u)) (i u)) :=
  every_flag (B := fun _ z u a => ∀ b, Flag (n u) (s u) (field z (d u)) (i u) true b →
      Test (n u) (s u) (field z (d u)) (field z (r u)) (i u) a b) base hn hs hi false
    (every_flag (B := fun _ z p b =>
        Test (n p.1) (s p.1) (field z (d p.1)) (field z (r p.1)) (i p.1) p.2 b)
      base.prev hn.prev hs.prev hi.prev true
      (test_holds base.prev.prev hn.prev.prev hs.prev.prev row.prev.prev hi.prev.prev
        (current C).prev.expr (current C.more).expr))

theorem eval_holds (base : Expr C d) (hn : Var C n) (hs : Var C s) (row : Expr C r) :
    Holds C (fun _ z u => Eval z (d u) (n u) (s u) (r u)) := by
  have zero := (row.add (raw_expr hn.expr)).bit.falseBit
  have one := (row.add (raw_expr hn.expr).next).bit
  have steps := hs.below (B := fun _ z u h =>
    Step (n u) (s u) (field z (d u)) (field z (r u)) h)
    (step_holds base.prev hn.prev.expr hs.prev.expr row.prev (current C).expr)
  have readout := every_flag (B := fun _ z u j =>
      outputAt z (r u) (n u) (s u) = field z (r u) j) base hn.expr hs.expr hs.expr false
    (same_holds (outputAt_holds row.prev hn.prev.expr hs.prev.expr)
      (row.prev.add (current C).expr).bit)
  exact zero.and (one.and (steps.and readout))

end PNP.Pure.Tape.TraceBound.Gate

#print axioms PNP.Pure.Tape.TraceBound.Gate.bit_same
#print axioms PNP.Pure.Tape.TraceBound.Gate.bit_and
#print axioms PNP.Pure.Tape.TraceBound.Gate.bit_or
#print axioms PNP.Pure.Tape.TraceBound.Gate.bit_not
#print axioms PNP.Pure.Tape.TraceBound.Gate.bit_mux
#print axioms PNP.Pure.Tape.TraceBound.Gate.mux_holds
#print axioms PNP.Pure.Tape.TraceBound.Gate.logic_holds
#print axioms PNP.Pure.Tape.TraceBound.Gate.same_holds
#print axioms PNP.Pure.Tape.TraceBound.Gate.test_holds
#print axioms PNP.Pure.Tape.TraceBound.Gate.step_holds
#print axioms PNP.Pure.Tape.TraceBound.Gate.eval_holds
