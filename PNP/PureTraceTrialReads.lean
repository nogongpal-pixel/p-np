import PNP.PureTraceTrialForm

/-!
# Cursor formulas for the fifteen prescribed rows

The selected time and head, preserved column and candidate new head
are taken directly from rows 6, 5 and 11. Every other occurrence of
each coordinate is checked against these four fields.
-/

namespace PNP.Pure.Tape.TraceBound.Trial

open Cursor

variable {A : Type} {C : Ctx A}
  {n s base span v q a u b : A → Nat}

theorem reads_form (hn : Var C n) (hs : Expr C s)
    (hb : Expr C base) (hl : Expr C span) (hv : Expr C v)
    (hq : Expr C q) (ha : Expr C a) (hu : Expr C u) (hw : Expr C b) :
    Holds C (fun _ z x =>
      let p := point z (n x) (base x) (span x)
      Reads p (labels (small z (s x) (n x)) (n x) (v x) (q x) (a x) (u x) (b x))
        (n x) (p 6 1) (p 6 2) (p 5 2) (p 11 2)) := by
  have coord := shift_form hn.expr hb hl
  have tiny := fun (r d : Nat) {k : A → Nat} (hk : Expr C k) =>
    Binary.small_holds hs hn (coord r d) hk
  have same := fun (r d l m : Nat) => Binary.equal_holds hn (coord r d) (coord l m)
  have z0 := Cursor.number C 0
  have endRow := fun (r : Nat) {k : A → Nat} (hk : Expr C k) =>
    (tiny r 3 hk).and ((tiny r 4 z0).and (tiny r 5 z0))
  have tag := fun (r d : Nat) => tiny r 0 (Cursor.number C d)
  have tick := fun (r : Nat) => (Binary.next_holds hn (coord 6 1) (coord r 1)).congr
    (Q := fun _ z x => point z (n x) (base x) (span x) r 1 =
      point z (n x) (base x) (span x) 6 1 + 1)
    (fun _ _ _ => ⟨Eq.symm,Eq.symm⟩)
  unfold Reads
  apply finite_all 15
  intro r hr
  match r with
  | 0 => exact (tag 0 0).and ((tiny 0 1 hv).and
      ((tiny 0 2 z0).and (endRow 0 z0)))
  | 1 => exact (tag 1 2).and ((tiny 1 1 z0).and
      ((tiny 1 2 z0).and (endRow 1 z0)))
  | 2 => exact (tag 2 1).and ((tiny 2 1 z0).and
      ((tiny 2 2 hq).and (endRow 2 z0)))
  | 3 => exact (tag 3 3).and ((tiny 3 1 z0).and
      ((tiny 3 2 hv).and (endRow 3 ha)))
  | 4 => exact (tag 4 3).and ((tiny 4 1 z0).and
      ((tiny 4 2 (hn.expr.add hv)).and (endRow 4 ha)))
  | 5 => exact (tag 5 3).and ((tiny 5 1 z0).and
      ((same 5 2 5 2).and (endRow 5 ha)))
  | 6 => exact (tag 6 2).and ((same 6 1 6 1).and
      ((same 6 2 6 2).and (endRow 6 z0)))
  | 7 => exact (tag 7 1).and ((same 7 1 6 1).and
      ((tiny 7 2 hq).and (endRow 7 z0)))
  | 8 => exact (tag 8 3).and ((same 8 1 6 1).and
      ((same 8 2 6 2).and (endRow 8 ha)))
  | 9 => exact (tag 9 1).and ((tick 9).and
      ((tiny 9 2 hu).and (endRow 9 z0)))
  | 10 => exact (tag 10 3).and ((tick 10).and
      ((same 10 2 6 2).and (endRow 10 hw)))
  | 11 => exact (tag 11 2).and ((tick 11).and
      ((same 11 2 11 2).and (endRow 11 z0)))
  | 12 => exact (tag 12 3).and ((same 12 1 6 1).and
      ((same 12 2 5 2).and (endRow 12 ha)))
  | 13 => exact (tag 13 3).and ((tick 13).and
      ((same 13 2 5 2).and (endRow 13 ha)))
  | 14 => exact (tag 14 1).and ((Binary.atTop_holds hn (coord 14 1)).and
      ((tiny 14 2 hq).and (endRow 14 z0)))
  | k+15 => exact (Nat.not_le_of_lt hr (Nat.le_add_left _ _)).elim

end PNP.Pure.Tape.TraceBound.Trial

#print axioms PNP.Pure.Tape.TraceBound.Trial.reads_form
