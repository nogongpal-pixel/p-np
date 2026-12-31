import PNP.PureAntiData

/-!
# A polynomial-time check of the inductive certificate
-/

namespace PNP.Pure.Tape.TraceBound.Anti

open Universal Cursor DiagonalTime

variable {A : Type} {C : Ctx A} {L R n t q h a u b w j k i : A → Nat}

theorem some_le {B : ∀ n, Word n → A → Nat → Prop} (v : Var C L)
    (d : Holds C.more (fun m x p => B m x p.1 p.2)) :
    Holds C (fun m x a => ∃ r, r ≤ L a ∧ B m x a r) := by
  have chk := some_pos (C := C) (B := fun m x a r => r ≤ L a ∧ B m x a r)
    (((current C).le v.prev).and d)
  refine Checks.congr chk ?_
  intro N x e valid
  constructor
  · rintro ⟨r,le,ok⟩
    exact ⟨r,Nat.le_trans le (v.bound valid),le,ok⟩
  · rintro ⟨r,_,le,ok⟩
    exact ⟨r,le,ok⟩

theorem live_form (R : A → Nat) (l : Expr C L) (s : Expr C n) (ht : Expr C t)
    (hq : Expr C q) (hh : Expr C h) :
    Holds C (fun _ x v =>
      Live (DiagonalTime.ports x (L v) (R v) (n v)) (t v) (q v) (h v)) :=
  cert_form R l s (Cursor.number C 1) ht hq hh (Cursor.number C 0) (Cursor.number C 0)

theorem has_form (R : A → Nat) (l : Expr C L) (s : Expr C n) (ht : Expr C t)
    (hq : Expr C q) (hh : Expr C h) (hi : Expr C i) (ha : Expr C a) :
    Holds C (fun _ x v =>
      Has (DiagonalTime.ports x (L v) (R v) (n v)) (t v) (q v) (h v) (i v) (a v)) :=
  cert_form R l s (Cursor.number C 3) ht hq hh hi ha

theorem seed_form (l : Var C L) (r : Var C R) (s : Var C n) :
    Holds C (fun _ x v => Seed (DiagonalTime.ports x (L v) (R v) (n v)) (L v) (R v) (n v)) := by
  unfold Seed All
  apply r.upTo
  have state := current C
  have zero := Cursor.number C.more 0
  refine (flag_form _ r.prev.expr s.prev.expr 0 state.expr).imp
    ((live_form _ l.prev.expr s.prev.expr zero state.expr zero).and ?_)
  apply r.prev.upTo
  have sym := current C.more
  refine Holds.and ?_ ((flag_form _ r.prev.prev.expr s.prev.prev.expr 1 sym.expr).imp ?_)
  · apply s.prev.prev.below
    have col := current C.more.more
    exact (letter_form _ r.prev.prev.prev.expr s.prev.prev.prev.expr
      sym.prev.expr (input_form _ _ _ col.expr)).imp (has_form _ l.prev.prev.prev.expr s.prev.prev.prev.expr zero.prev.prev
      state.prev.prev.expr zero.prev.prev col.expr sym.prev.expr)
  · apply l.prev.prev.upTo
    have col := current C.more.more
    exact (s.prev.prev.prev.le col).imp (has_form _ l.prev.prev.prev.expr s.prev.prev.prev.expr
      zero.prev.prev state.prev.prev.expr zero.prev.prev col.expr sym.prev.expr)

theorem carry_form (l : Var C L) (r : Var C R) (s : Var C n)
    (ht : Var C t) (hq : Var C q) (hh : Var C h)
    (hk : Var C k) (hu : Var C u) (hj : Var C j) (hb : Var C b) :
    Holds C (fun _ x v => Carry (DiagonalTime.ports x (L v) (R v) (n v)) (L v) (R v)
      (t v) (q v) (h v) (k v) (u v) (j v) (b v)) := by
  unfold Carry All
  refine (live_form _ l.expr s.expr hk.expr hu.expr hj.expr).and
    ((has_form _ l.expr s.expr hk.expr hu.expr hj.expr hh.expr hb.expr).and ?_)
  apply l.upTo
  have col := current C
  refine ((col.eq hh.prev).not.or (hh.prev.eq l.prev)).imp ?_
  apply r.prev.upTo
  have sym := (current C.more).expr
  have old := has_form (fun v => R v.1.1) l.prev.prev.expr s.prev.prev.expr
    ht.prev.prev.expr hq.prev.prev.expr hh.prev.prev.expr col.prev.expr sym
  exact old.imp (has_form _ l.prev.prev.expr s.prev.prev.expr hk.prev.prev.expr
    hu.prev.prev.expr hj.prev.prev.expr col.prev.expr sym)

theorem link_form (l : Var C L) (r : Var C R) (s : Var C n)
    (ht : Var C t) (hq : Var C q) (hh : Var C h) (ha : Var C a)
    (hu : Var C u) (hb : Var C b) (hw : Var C w) :
    Holds C (fun _ x v => Link (DiagonalTime.ports x (L v) (R v) (n v)) (L v) (R v)
      (t v) (q v) (h v) (a v) (u v) (b v) (w v)) := by
  unfold Link Safe All Motion
  refine ((hq.eq hu).imp ((ha.eq hb).imp
    ((hw.value 1).imp (flag_form _ r.expr s.expr 4 hq.expr).not))).and ?_
  apply l.upTo
  have dest := current C
  refine ((moves_readable hh.prev hw.prev dest).or
    ((hh.prev.eq l.prev).and (dest.eq l.prev))).imp ?_
  apply some_le l.prev
  exact carry_form l.prev.prev r.prev.prev s.prev.prev ht.prev.prev hq.prev.prev
    hh.prev.prev (current C.more) hu.prev.prev dest.prev hb.prev.prev

theorem closed_form (l : Var C L) (r : Var C R) (s : Var C n) :
    Holds C (fun _ x v =>
      Closed (DiagonalTime.ports x (L v) (R v) (n v)) (L v) (R v) (n v)) := by
  unfold Closed All
  refine (seed_form l r s).and ?_
  apply l.upTo
  apply r.prev.upTo
  apply l.prev.prev.upTo
  have ht := (current C).prev.prev
  have hq := (current C.more).prev
  have hh := current C.more.more
  refine (live_form _ l.prev.prev.prev.expr s.prev.prev.prev.expr ht.expr hq.expr hh.expr).imp ?_
  apply r.prev.prev.prev.upTo
  have ha := current C.more.more.more
  refine (has_form _ l.prev.prev.prev.prev.expr s.prev.prev.prev.prev.expr ht.prev.expr
    hq.prev.expr hh.prev.expr hh.prev.expr ha.expr).imp ?_
  apply r.prev.prev.prev.prev.upTo
  apply r.prev.prev.prev.prev.prev.upTo
  apply r.prev.prev.prev.prev.prev.prev.upTo
  have hu := (current C.more.more.more.more).prev.prev
  have hb := (current C.more.more.more.more.more).prev
  have hw := current C.more.more.more.more.more.more
  have big := l.prev.prev.prev.prev.prev.prev.prev
  have small := r.prev.prev.prev.prev.prev.prev.prev
  have src := s.prev.prev.prev.prev.prev.prev.prev
  refine (program_form _ small.expr src.expr (Cursor.number _ 5)
    hq.prev.prev.prev.prev.expr ha.prev.prev.prev.expr hu.expr hb.expr hw.expr).imp ?_
  exact link_form big small src ht.prev.prev.prev.prev hq.prev.prev.prev.prev hh.prev.prev.prev.prev
    ha.prev.prev.prev hu hb hw

theorem checker : InP Anti.check := by
  apply Holds.closed
  unfold Anti.check
  apply some_pos
  apply some_pos
  apply some_pos
  have l := (current emptyCtx).prev.prev
  have r := (current emptyCtx.more).prev
  have s := current emptyCtx.more.more
  exact (form_read l r s).and (closed_form l r s)

theorem language_np {p : Nat → Nat} (hp : Poly p) : InNP (language p) :=
  ⟨Anti.check,fun n => certSize (p n),checker,certSize_poly.compose hp,fun _ _ => Iff.rfl⟩

theorem fixed_np : InNP fixed := language_np (.add .variableN .variableN)

end PNP.Pure.Tape.TraceBound.Anti

#print axioms PNP.Pure.Tape.TraceBound.Anti.some_le
#print axioms PNP.Pure.Tape.TraceBound.Anti.live_form
#print axioms PNP.Pure.Tape.TraceBound.Anti.has_form
#print axioms PNP.Pure.Tape.TraceBound.Anti.seed_form
#print axioms PNP.Pure.Tape.TraceBound.Anti.carry_form
#print axioms PNP.Pure.Tape.TraceBound.Anti.link_form
#print axioms PNP.Pure.Tape.TraceBound.Anti.closed_form
#print axioms PNP.Pure.Tape.TraceBound.Anti.checker
#print axioms PNP.Pure.Tape.TraceBound.Anti.language_np
#print axioms PNP.Pure.Tape.TraceBound.Anti.fixed_np
