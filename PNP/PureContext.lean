import PNP.PureTerm

/-!
# Contexts for bounded formulas

An assignment depends on the first k registers. Extending a context
adds one natural number to the assignment. No equality between
register banks or predicates is assumed.
-/

namespace PNP.Pure.Tape.Cursor

structure Ctx (A : Type) where
  count : Nat
  get : Store → A
  fixed : ∀ e i a, count ≤ i → get (write e i a) = get e

variable {A : Type} {C : Ctx A} {f g : A → Nat} {P Q : ∀ n, Word n → A → Prop}

def emptyCtx : Ctx Unit := ⟨0,fun _ => (),fun _ _ _ _ => rfl⟩

def Ctx.more (C : Ctx A) : Ctx (A × Nat) where
  count := C.count+1
  get := fun e => (C.get e,e C.count)
  fixed := by
    intro e i a le
    rw [C.fixed _ _ _ (Nat.le_of_succ_le le),write_ne _ _ _ _ (Nat.ne_of_lt le)]

def Holds (C : Ctx A) (P : ∀ n, Word n → A → Prop) :=
  Checks C.count (fun n x e => P n x (C.get e))

def Var (C : Ctx A) (f : A → Nat) :=
  ∃ i, i < C.count ∧ ∀ e, f (C.get e) = e i

def Expr (C : Ctx A) (f : A → Nat) :=
  Term C.count (fun e => f (C.get e))

theorem current (C : Ctx A) : Var C.more Prod.snd :=
  ⟨C.count,Nat.lt_succ_self _,fun _ => rfl⟩

theorem Var.prev (h : Var C f) : Var C.more (fun a => f a.1) :=
  h.elim fun i r => ⟨i,Nat.lt_succ_of_lt r.1,r.2⟩

theorem Expr.prev (h : Expr C f) : Expr C.more (fun a => f a.1) :=
  Term.weaken h (Nat.le_succ C.count)

theorem Var.bound (h : Var C f) {n : Nat} {e : Store} (v : Valid n C.count e) :
    f (C.get e) ≤ n :=
  h.elim fun i r => Nat.le_trans (Nat.le_of_eq (r.2 e)) (v i r.1)

theorem Holds.congr (h : Holds C P)
    (eq : ∀ n (x : Word n) a, Q n x a ↔ P n x a) :
    Holds C Q :=
  Checks.congr h fun n x e _ => eq n x (C.get e)

theorem Holds.not (h : Holds C P) : Holds C (fun n x a => ¬P n x a) :=
  Checks.not h

theorem Holds.and (h : Holds C P) (g : Holds C Q) :
    Holds C (fun n x a => P n x a ∧ Q n x a) := Checks.and h g

theorem Holds.or (h : Holds C P) (g : Holds C Q) :
    Holds C (fun n x a => P n x a ∨ Q n x a) := Checks.or h g

theorem Holds.imp (h : Holds C P) (g : Holds C Q) :
    Holds C (fun n x a => P n x a → Q n x a) := Checks.imp h g

theorem Holds.iff (h : Holds C P) (g : Holds C Q) :
    Holds C (fun n x a => P n x a ↔ Q n x a) := Checks.iff h g

theorem Holds.closed {F : Family} (h : Holds emptyCtx (fun n x _ => F n x)) : InP F :=
  decidable_in_p h

theorem Ctx.fresh (C : Ctx A) (e : Store) (i : Nat) :
    C.more.get (write e C.count i) = (C.get e,i) := by
  change (C.get (write e C.count i),write e C.count i C.count) = _
  rw [C.fixed _ _ _ (Nat.le_refl _),write_self]

variable {B : ∀ n, Word n → A → Nat → Prop}

theorem some_pos (h : Holds C.more (fun n x p => B n x p.1 p.2)) :
    Holds C (fun n x a => ∃ i, i ≤ n ∧ B n x a i) := by
  refine Checks.congr (Checks.some h) ?_
  intro n x e _
  constructor
  · rintro ⟨i,lo,p⟩
    refine ⟨i,lo,?_⟩
    change B n x (C.more.get _).1 (C.more.get _).2
    rw [C.fresh]
    exact p
  · rintro ⟨i,lo,p⟩
    change B n x (C.more.get _).1 (C.more.get _).2 at p
    rw [C.fresh] at p
    exact ⟨i,lo,p⟩

theorem every_pos (h : Holds C.more (fun n x p => B n x p.1 p.2)) :
    Holds C (fun n x a => ∀ i, i ≤ n → B n x a i) := by
  refine Checks.congr (Checks.all h) ?_
  intro n x e _
  constructor
  · intro all i le
    change B n x (C.more.get _).1 (C.more.get _).2
    rw [C.fresh]
    exact all i le
  · intro all i le
    have p := all i le
    change B n x (C.more.get _).1 (C.more.get _).2 at p
    rw [C.fresh] at p
    exact p

end PNP.Pure.Tape.Cursor

#print axioms PNP.Pure.Tape.Cursor.current
#print axioms PNP.Pure.Tape.Cursor.Var.prev
#print axioms PNP.Pure.Tape.Cursor.Expr.prev
#print axioms PNP.Pure.Tape.Cursor.Var.bound
#print axioms PNP.Pure.Tape.Cursor.Holds.congr
#print axioms PNP.Pure.Tape.Cursor.Holds.not
#print axioms PNP.Pure.Tape.Cursor.Holds.and
#print axioms PNP.Pure.Tape.Cursor.Holds.or
#print axioms PNP.Pure.Tape.Cursor.Holds.imp
#print axioms PNP.Pure.Tape.Cursor.Holds.iff
#print axioms PNP.Pure.Tape.Cursor.Holds.closed
#print axioms PNP.Pure.Tape.Cursor.Ctx.fresh
#print axioms PNP.Pure.Tape.Cursor.some_pos
#print axioms PNP.Pure.Tape.Cursor.every_pos
