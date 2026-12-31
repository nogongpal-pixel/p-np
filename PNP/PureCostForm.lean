import PNP.PureCostData

/-!
# Bounded checks for all supplied evaluation rows

The number of lanes is an external constant. Unrolling a finite
conjunction also covers ambient lengths below six.
-/

namespace PNP.Pure.Tape.Peak.Cert

open TraceBound Universal Lift Cursor

variable {A : Type} {C : Ctx A} {L S B F n t s r i : A → Nat}

theorem finite_checks {P : ∀ M, Word M → A → Nat → Prop}
    (u : Nat) (ok : ∀ a, Holds C (fun M z x => P M z x a)) :
    Holds C (fun M z x => ∀ a, a < u → P M z x a) := by
  induction u with
  | zero =>
    apply ((ok 0).imp (ok 0)).congr
    exact fun _ _ _ => ⟨fun _ => id, fun _ a lt => (Nat.not_lt_zero a lt).elim⟩
  | succ u ih =>
    apply (ih.and (ok u)).congr
    intro M z x
    exact ⟨fun h => ⟨fun a lt => h _ (Nat.lt_succ_of_lt lt), h _ (Nat.lt_succ_self _)⟩,
      fun p a lt => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt)).elim (p.1 a)
        (fun eq => eq.symm ▸ p.2)⟩

theorem row_expr (base : Expr C B) (h : Expr C n) (a : Expr C s) (index : Expr C i) :
    Expr C (fun x => rowAt (B x) (n x) (s x) (i x)) :=
  base.add ((Gate.tableSize_expr h a).add (index.mul (Gate.rowSpan_expr h a)))

theorem lanes_form (l : Expr C L) (sheet : Expr C S) (row : Expr C r)
    (h : Var C n) (index : Expr C i) :
    Holds C (fun _ z x => Lanes z (L x) (S x) (r x) (n x) (i x)) := by
  unfold Lanes
  apply finite_checks
  intro lane
  have start := (Cursor.number C lane).mul h.expr.next
  have address := Binary.slot_expr sheet l index
  refine Holds.and ?_ (row.add (start.add h.expr)).bit.falseBit
  apply h.below
  have j := (current C).expr
  exact Binary.same_holds (row.prev.add (start.prev.add j)) (address.prev.add j)

theorem valid_form (l : Var C L) (sheet : Expr C S) (base : Expr C B) (f : Expr C F)
    (h : Var C n) (count : Var C t) (a : Var C s) :
    Holds C (fun _ z x => Valid z (L x) (S x) (B x) (F x) (n x) (t x) (s x)) := by
  unfold Valid
  refine (Gate.valid_holds base h a).and ?_
  apply count.below
  have j := (current C).expr
  have row := row_expr base.prev h.expr.prev a.expr.prev j
  exact (Gate.eval_holds base.prev h.prev a.prev row).and
    ((lanes_form l.expr.prev sheet.prev row h.prev j).and
      (Binary.same_holds (row.add (Gate.outOff_expr h.expr.prev a.expr.prev)) (f.prev.add j)))

end PNP.Pure.Tape.Peak.Cert

#print axioms PNP.Pure.Tape.Peak.Cert.finite_checks
#print axioms PNP.Pure.Tape.Peak.Cert.row_expr
#print axioms PNP.Pure.Tape.Peak.Cert.lanes_form
#print axioms PNP.Pure.Tape.Peak.Cert.valid_form
