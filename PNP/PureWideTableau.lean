import PNP.PureWidePorts

/-!
# Checking all clauses of the original tableau on the virtual word

The two outer variables remain unchanged while the quantified
positions of the original checker are introduced.
-/

namespace PNP.Pure.Tape.Wide

open PNP.Pure.Tape.Universal PNP.Pure.Tape.Cursor

variable {A : Type} {C : Ctx A} {L K S R n t h q a u b w : A → Nat}
variable (l : Var C L) (k : Var C K)

include l k

theorem initial_read (s : Var C S) (r : Var C R) (len : Var C n) :
    Holds C (fun _ z x => Initial (data (view z (L x) (K x)) (S x) (R x))
      (S x) (R x) (n x)) := by
  unfold Initial All
  have zero := Cursor.number C 0
  refine (head_read l k R s.expr zero zero).and (Holds.and ?_ ?_)
  · apply r.upTo
    exact (flag_read l.prev k.prev _ r.prev.expr 0 (current C).expr).imp
      (state_read l.prev k.prev _ s.prev.expr (Cursor.number _ 0) (current C).expr)
  · apply r.upTo
    have sym := (current C).expr
    refine Holds.and ?_ ((flag_read l.prev k.prev _ r.prev.expr 1 sym).imp ?_)
    · apply len.prev.upTo
      have pos := current C.more
      have ll := l.prev.prev
      have kk := k.prev.prev
      have ss := s.prev.prev.expr
      have rr := r.prev.prev.expr
      refine (pos.lt len.prev.prev).imp (Holds.and ?_ ?_)
      · exact (letter_read ll kk _ rr sym.prev (input_read ll kk _ rr pos.expr)).imp
          (cell_read ll kk _ ss (Cursor.number _ 0) pos.expr sym.prev)
      · exact (letter_read ll kk _ rr sym.prev (guess_read ll kk _ ss pos.expr)).imp
          (cell_read ll kk _ ss (Cursor.number _ 0) (len.prev.prev.expr.add pos.expr) sym.prev)
    · apply s.prev.upTo
      have pos := current C.more
      have nn := len.prev.prev.expr
      exact ((nn.add nn).le pos).imp
        (cell_read l.prev.prev k.prev.prev _ s.prev.prev.expr (Cursor.number _ 0) pos.expr sym.prev)

theorem update_read (R : A → Nat) (s : Var C S) (time : Var C t) (pos : Var C h)
    (next : Var C u) (out : Var C b) (dir : Var C w) :
    Holds C (fun _ z x => Update (data (view z (L x) (K x)) (S x) (R x))
      (S x) (t x) (h x) (u x) (b x) (w x)) := by
  unfold Update All
  have later := time.expr.next
  refine (state_read l k R s.expr later next.expr).and
    ((cell_read l k R s.expr later pos.expr out.expr).and ?_)
  apply s.upTo
  exact (moves_readable pos.prev dir.prev (current C)).imp
    (head_read l.prev k.prev _ s.prev.expr later.prev (current C).expr)

theorem effect_read (s : Var C S) (r : Var C R) (time : Var C t)
    (pos : Var C h) (state : Var C q) (sym : Var C a) :
    Holds C (fun _ z x => All (R x) fun u => All (R x) fun b => All (R x) fun w =>
      (data (view z (L x) (K x)) (S x) (R x)).program 5 (q x) (a x) u b w = true →
        Update (data (view z (L x) (K x)) (S x) (R x)) (S x) (t x) (h x) u b w) := by
  unfold All
  apply r.upTo
  apply r.prev.upTo
  apply r.prev.prev.upTo
  have ll := l.prev.prev.prev
  have kk := k.prev.prev.prev
  have next := (current C).prev.prev
  have out := (current C.more).prev
  have dir := current C.more.more
  have test := program_read ll kk (fun x => S x.1.1.1) r.prev.prev.prev.expr (Cursor.number _ 5)
    state.prev.prev.prev.expr sym.prev.prev.prev.expr next.expr out.expr dir.expr
  exact test.imp (update_read ll kk _ s.prev.prev.prev time.prev.prev.prev pos.prev.prev.prev
    next out dir)

theorem act_read (s : Var C S) (r : Var C R) (time : Var C t) :
    Holds C (fun _ z x => Act (data (view z (L x) (K x)) (S x) (R x)) (S x) (R x) (t x)) := by
  unfold Act All
  apply s.upTo
  have pos := current C
  refine (head_read l.prev k.prev _ s.prev.expr time.prev.expr pos.expr).imp ?_
  apply r.prev.upTo
  have state := current C.more
  refine (state_read l.prev.prev k.prev.prev _ s.prev.prev.expr time.prev.prev.expr state.expr).imp ?_
  apply r.prev.prev.upTo
  have sym := current C.more.more
  have ll := l.prev.prev.prev
  have kk := k.prev.prev.prev
  have ss := s.prev.prev.prev
  have tick := time.prev.prev.prev
  exact (cell_read ll kk _ ss.expr tick.expr pos.prev.prev.expr sym.expr).imp
    (effect_read ll kk ss r.prev.prev.prev tick pos.prev.prev state.prev sym)

theorem keep_read (s : Var C S) (r : Var C R) (time : Var C t) :
    Holds C (fun _ z x => Keep (data (view z (L x) (K x)) (S x) (R x)) (S x) (R x) (t x)) := by
  unfold Keep All
  apply s.upTo
  have pos := current C
  refine (head_read l.prev k.prev _ s.prev.expr time.prev.expr pos.expr).imp ?_
  apply s.prev.upTo
  have i := current C.more
  refine (i.eq pos.prev).not.imp ?_
  apply r.prev.prev.upTo
  have sym := (current C.more.more).expr
  have ll := l.prev.prev.prev
  have kk := k.prev.prev.prev
  have ss := s.prev.prev.prev.expr
  have tick := time.prev.prev.prev.expr
  exact (cell_read ll kk _ ss tick i.prev.expr sym).imp (cell_read ll kk _ ss tick.next i.prev.expr sym)

theorem final_read (s : Var C S) (r : Var C R) :
    Holds C (fun _ z x => Final (data (view z (L x) (K x)) (S x) (R x)) (S x) (R x)) := by
  unfold Final All
  apply r.upTo
  exact (state_read l.prev k.prev _ s.prev.expr s.prev.expr (current C).expr).imp
    (flag_read l.prev k.prev _ r.prev.expr 4 (current C).expr)

theorem tableau_read (s : Var C S) (r : Var C R) (len : Var C n) :
    Holds C (fun _ z x => Tableau (data (view z (L x) (K x)) (S x) (R x))
      (S x) (R x) (n x)) := by
  unfold Tableau All
  refine (initial_read l k s r len).and (Holds.and ?_ (final_read l k s r))
  apply s.upTo
  have tick := current C
  exact (tick.lt s.prev).imp ((act_read l.prev k.prev s.prev r.prev tick).and
    (keep_read l.prev k.prev s.prev r.prev tick))

end PNP.Pure.Tape.Wide

#print axioms PNP.Pure.Tape.Wide.initial_read
#print axioms PNP.Pure.Tape.Wide.update_read
#print axioms PNP.Pure.Tape.Wide.effect_read
#print axioms PNP.Pure.Tape.Wide.act_read
#print axioms PNP.Pure.Tape.Wide.keep_read
#print axioms PNP.Pure.Tape.Wide.final_read
#print axioms PNP.Pure.Tape.Wide.tableau_read
