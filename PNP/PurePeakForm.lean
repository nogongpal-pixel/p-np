import PNP.PurePeakOffer
import PNP.PureCost

/-!
# The polynomial bottom test in the three-block expression
-/

namespace PNP.Pure.Tape.Peak

open TraceBound Universal Lift

open Cursor

variable {A : Type} {C : Ctx A} {L U W n t s i : A → Nat}


theorem flag_form (l : Expr C L) : Expr C (fun v => flags (L v)) :=
  ((Cursor.number C 4).mul l).next

theorem sheet_form (l : Expr C L) : Expr C (fun v => sheetAt (L v)) :=
  l.add (l.add (flag_form l))

theorem layout_form (l : Var C L) (u : Var C U) (w : Var C W) :
    Holds C (fun N _ v => Layout N (L v) (U v) (W v)) := by
  have offer := (l.expr.add (flag_form l.expr)).add (Binary.span_expr l.expr)
  have contest := u.expr.add (Cert.amount_expr u.expr)
  exact ((l.expr.add offer).eq u).and (((u.expr.add contest).eq w).and
    (w.expr.add (Cert.amount_expr w.expr)).endAt)

theorem address_form (l : Var C L) (h : Var C n) (index : Var C i) :
    Holds C (fun _ z v => Address z (L v) (n v) (i v)) := by
  have row := Binary.slot_expr (sheet_form l.expr) l.expr index.expr
  unfold Address
  apply h.below
  have j := (current C).expr
  exact Gate.same_holds (Test.field_form j 1) (row.prev.add j).bit

theorem positive_form (l : Var C L) (h : Var C n) (k : Var C t) :
    Holds C (fun _ z v => Positive z (L v) (n v) (t v)) := by
  unfold Positive
  apply someBelow k
  exact (address_form l.prev h.prev (current C)).and
    (l.expr.prev.add (current C).expr).bit

theorem gap_form (h : Var C n) :
    Holds C (fun _ z v => Gap z (n v)) := by
  refine (Test.field_form h.expr 2).and ?_
  apply h.below
  exact (Test.field_form (current C).expr 2).falseBit

theorem offer_form (l : Var C L) (h : Var C n) (k : Var C t) (r : Var C s) :
    Holds C (fun _ z v => Offer z (L v) (n v) (t v) (s v)) := by
  have len := ((Cursor.number C 3).mul (h.expr.add k.expr)).eq l
  exact len.and ((gap_form h).and (((flag_form l.expr).le r).not.and
    ((first_form (l.expr.add l.expr) r).and
      ((Binary.good_holds (sheet_form l.expr) l).and (positive_form l h k)))))

theorem challenge_form (l : Var C L) (u : Var C U) (h : Var C n)
    (k : Var C t) (r : Var C s) :
    Holds C (fun _ z v => Challenge z (L v) (U v) (n v) (t v) (s v)) := by
  unfold Challenge
  apply someBelow r
  exact Cert.valid_form l.prev (sheet_form l.expr).prev (u.expr.add u.expr).prev
    l.expr.prev h.prev k.prev (current C)

theorem reply_form (l : Var C L) (u : Var C U) (w : Var C W)
    (h : Var C n) (k : Var C t) (r : Var C s) :
    Holds C (fun _ z v => Reply z (L v) (U v) (W v) (n v) (t v) (s v)) := by
  unfold Reply
  apply someAtMost r
  have early := before_form k.prev u.expr.prev l.expr.prev
  exact (early.imp ((current C).lt r.prev)).and
    (Cert.valid_form l.prev (sheet_form l.expr).prev w.expr.prev
      u.expr.prev h.prev k.prev (current C))

theorem check_p : InP check := by
  apply Holds.closed
  unfold check
  apply some_pos
  apply some_pos
  apply some_pos
  apply some_pos
  apply some_pos
  apply some_pos
  have l := (current emptyCtx).prev.prev.prev.prev.prev
  have u := (current emptyCtx.more).prev.prev.prev.prev
  have w := (current emptyCtx.more.more).prev.prev.prev
  have h := (current emptyCtx.more.more.more).prev.prev
  have k := (current emptyCtx.more.more.more.more).prev
  have r := current emptyCtx.more.more.more.more.more
  exact (layout_form l u w).and ((offer_form l h k r).and
    ((challenge_form l u h k r).not.and (reply_form l u w h k r)))

theorem request_p (eq : PeqNP) : InP request :=
  three_blocks eq offer contest Cert.amount offer_poly contest_poly Cert.amount_poly check_p

theorem maximal_in_e (eq : PeqNP) : InE maximal :=
  in_e_of_padded (request_p eq)

end PNP.Pure.Tape.Peak

#print axioms PNP.Pure.Tape.Peak.flag_form
#print axioms PNP.Pure.Tape.Peak.sheet_form
#print axioms PNP.Pure.Tape.Peak.layout_form
#print axioms PNP.Pure.Tape.Peak.address_form
#print axioms PNP.Pure.Tape.Peak.positive_form
#print axioms PNP.Pure.Tape.Peak.gap_form
#print axioms PNP.Pure.Tape.Peak.offer_form
#print axioms PNP.Pure.Tape.Peak.challenge_form
#print axioms PNP.Pure.Tape.Peak.reply_form
#print axioms PNP.Pure.Tape.Peak.check_p
#print axioms PNP.Pure.Tape.Peak.request_p
#print axioms PNP.Pure.Tape.Peak.maximal_in_e
