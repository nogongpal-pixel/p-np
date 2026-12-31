import PNP.PureWideData

/-!
# Reading a virtual bit in a bounded context

The requested address may be larger than the physical input. The test
asks for a matching register value strictly below the virtual length K.
Both the address and the certificate offset are then bounded by K.
-/

namespace PNP.Pure.Tape.Wide

open PNP.Pure.Tape.Lift PNP.Pure.Tape.Universal PNP.Pure.Tape.Cursor

variable {A : Type} {C : Ctx A} {L K S R n i : A → Nat}

theorem exists_upTo {B : ∀ M, Word M → A → Nat → Prop}
    (k : Var C K) (h : Holds C.more (fun M z x => B M z x.1 x.2)) :
    Holds C (fun M z x => ∃ u, u ≤ K x ∧ B M z x u) := by
  have test := some_pos (C := C) (B := fun M z x u => u ≤ K x ∧ B M z x u)
    (((current C).le k.prev).and h)
  refine Checks.congr test ?_
  intro M z e valid
  constructor
  · rintro ⟨u,le,b⟩
    exact ⟨u,Nat.le_trans le (k.bound valid),le,b⟩
  · rintro ⟨u,_,le,b⟩
    exact ⟨u,le,b⟩

theorem start_form (l : Expr C L) : Expr C (fun x => start (L x)) :=
  (Cursor.number C 3).mul (l.add (size_form l).next)

theorem triple_form (i' : Expr C i) (b : Nat) : Expr C (fun x => 3*i x+b) :=
  ((Cursor.number C 3).mul i').add (Cursor.number C b)

theorem gap_form (l : Var C L) : Holds C (fun _ z x => Gap z (L x)) := by
  unfold Gap
  refine (triple_form l.expr 2).bit.and ?_
  apply l.below
  exact (triple_form (current C).expr 2).bit.falseBit

theorem read_form (l : Var C L) (k : Var C K) (pos : Expr C i) :
    Holds C (fun _ z x => stream (view z (L x) (K x)) (i x) = true) := by
  refine Holds.congr ?_ (fun _ _ _ => read_iff)
  apply exists_upTo k
  have u := current C
  refine (pos.prev.eq u).and ((u.lt k.prev).and (Holds.or ?_ ?_))
  · exact (u.lt l.prev).and (triple_form u.expr 1).bit
  · apply exists_upTo k.prev
    have j := (current C.more).expr
    exact ((l.prev.prev.expr.add j).eq u.prev).and
      (((start_form l.prev.prev.expr).add j).bit)

theorem header_read (l : Var C L) (k : Var C K) (r : Var C R) :
    Holds C (fun _ z x => HeaderOK (view z (L x) (K x)) (R x)) := by
  unfold HeaderOK
  refine (read_form l k r.expr).falseBit.and ?_
  apply r.below
  exact read_form l.prev k.prev (current C).expr

theorem marker_read (l : Var C L) (k : Var C K) (r : Var C R) (h : Var C n) :
    Holds C (fun _ z x => GapOK (view z (L x) (K x)) (R x) (n x)) := by
  unfold GapOK
  refine (read_form l k (slot_form r.expr h.expr 2)).and ?_
  apply h.below
  exact (read_form l.prev k.prev (slot_form r.prev.expr (current C).expr 2)).falseBit

theorem shape_read (l : Var C L) (k : Var C K) (s : Var C S) (r : Var C R) (h : Var C n) :
    Holds C (fun _ z x => Shape (view z (L x) (K x)) (S x) (R x) (n x)) :=
  ((s.expr.add (size_form s.expr)).eq k).and (((Cursor.number C 2).le r).and
    ((r.le s).and (((h.expr.add h.expr).le s).and
      ((header_read l k r).and (marker_read l k r h)))))

end PNP.Pure.Tape.Wide

#print axioms PNP.Pure.Tape.Wide.exists_upTo
#print axioms PNP.Pure.Tape.Wide.start_form
#print axioms PNP.Pure.Tape.Wide.triple_form
#print axioms PNP.Pure.Tape.Wide.gap_form
#print axioms PNP.Pure.Tape.Wide.read_form
#print axioms PNP.Pure.Tape.Wide.header_read
#print axioms PNP.Pure.Tape.Wide.marker_read
#print axioms PNP.Pure.Tape.Wide.shape_read
