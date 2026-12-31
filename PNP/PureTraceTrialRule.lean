import PNP.PureTraceTrialReads

/-!
# Cursor formulas for the local tableau rule
-/

namespace PNP.Pure.Tape.TraceBound.Trial

open Cursor

variable {A : Type} {C : Ctx A}
  {n R s base span off v q a u b w : A → Nat}

theorem input_form (hv : Expr C v) (R : A → Nat) :
    Holds C (fun _ z x => (view z (R x)).input (v x) = true) :=
  ((Cursor.number C 3).mul hv).next.bit

theorem program_form (hR : Expr C R) (d : Nat)
    (hq : Expr C q) (ha : Expr C a) (hu : Expr C u) (hb : Expr C b) (hw : Expr C w) :
    Holds C (fun _ z x => (view z (R x)).program d (q x) (a x) (u x) (b x) (w x) = true) :=
  ((Cursor.number C 3).mul
    (hR.next.add (Universal.place_form hR (Cursor.number C d) hq ha hu hb hw))).next.bit

theorem flag_form (hR : Expr C R) (d : Nat) (hq : Expr C q) :
    Holds C (fun _ z x => (view z (R x)).flag d (q x)) :=
  program_form hR d hq (Cursor.number C 0) (Cursor.number C 0)
    (Cursor.number C 0) (Cursor.number C 0)

theorem letter_form (hR : Expr C R) (ha : Expr C a)
    {f : ∀ M, Word M → A → Bool} (read : Holds C (fun M z x => f M z x = true)) :
    Holds C (fun M z x => (view z (R x)).letter (f M z x) (a x)) :=
  (read.falseBit.and (flag_form hR 2 ha)).or (read.and (flag_form hR 3 ha))

theorem result_form (hb : Expr C base) (hl : Expr C span) (ho : Expr C off) (r : Nat) :
    Holds C (fun _ z x => resultAt z (base x) (span x) (off x) r = true) :=
  ((row_form hb hl r).add ho).bit

theorem rule_form (hR : Expr C R) (base' : Expr C base) (hl : Expr C span) (ho : Expr C off)
    (hv : Expr C v) (hq : Expr C q) (ha : Expr C a)
    (hu : Expr C u) (hb : Expr C b) (hw : Expr C w)
    {blank moved away : ∀ M, Word M → A → Prop}
    (bl : Holds C blank) (mv : Holds C moved) (diff : Holds C away) :
    Holds C (fun M z x =>
      Rule (view z (R x)) (resultAt z (base x) (span x) (off x))
        (v x) (q x) (a x) (u x) (b x) (w x) (blank M z x) (moved M z x) (away M z x)) := by
  have out := result_form base' hl ho
  have update := (out 9).and ((out 10).and (mv.imp (out 11)))
  have prog := program_form hR 5 hq ha hu hb hw
  have act := (out 6).imp ((out 7).imp ((out 8).imp (prog.imp update)))
  have keep := (out 6).imp (diff.imp ((out 12).imp (out 13)))
  have finish := (out 14).imp (flag_form hR 4 hq)
  unfold Rule
  refine (out 0).falseBit.and ?_
  refine (out 1).and ?_
  refine ((flag_form hR 0 hq).imp (out 2)).and ?_
  refine ((letter_form hR ha (input_form hv R)).imp (out 3)).and ?_
  refine ((letter_form hR ha (out 0)).imp (out 4)).and ?_
  refine ((flag_form hR 1 ha).imp (bl.imp (out 5))).and ?_
  exact act.and (keep.and finish)

theorem local_form (hn : Var C n) (hR : Expr C R) (hs : Expr C s)
    (base' : Expr C base) (hl : Expr C span) (ho : Expr C off)
    (hv : Expr C v) (hq : Expr C q) (ha : Expr C a)
    (hu : Expr C u) (hb : Expr C b) (hw : Var C w) :
    Holds C (fun _ z x =>
      Local (view z (R x)) (resultAt z (base x) (span x) (off x)) (small z (s x) (n x))
        (point z (n x) (base x) (span x)) (n x) (v x) (q x) (a x) (u x) (b x) (w x)) := by
  have atField := shift_form hn.expr base' hl
  have time := atField 6 1
  have head := atField 6 2
  have cell := atField 5 2
  have next := atField 11 2
  have ready := ready_form hn time head cell next
  have reads := reads_form hn hs base' hl hv hq ha hu hb
  have bl := blank_form hn hs cell
  have mv := shifted_form hn hs head hw next
  have diff := (Binary.equal_holds hn cell head).not
  exact ready.imp (reads.imp (rule_form hR base' hl ho hv hq ha hu hb hw.expr bl mv diff))

end PNP.Pure.Tape.TraceBound.Trial

#print axioms PNP.Pure.Tape.TraceBound.Trial.input_form
#print axioms PNP.Pure.Tape.TraceBound.Trial.program_form
#print axioms PNP.Pure.Tape.TraceBound.Trial.flag_form
#print axioms PNP.Pure.Tape.TraceBound.Trial.letter_form
#print axioms PNP.Pure.Tape.TraceBound.Trial.result_form
#print axioms PNP.Pure.Tape.TraceBound.Trial.rule_form
#print axioms PNP.Pure.Tape.TraceBound.Trial.local_form
