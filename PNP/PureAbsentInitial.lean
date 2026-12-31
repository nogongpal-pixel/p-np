import PNP.PureAbsentData

/-!
# Checking the header followed by zero bits as the machine input

The variable test compares the requested position with the header
length as an expression, so it also applies to oversized headers.
The state, tape, head and program ports are unchanged.
-/

namespace PNP.Pure.Tape.TraceBound.Absent

open PNP.Pure.Tape.Universal PNP.Pure.Tape.Cursor

theorem source_iff {N L R i : Nat} {z : Word N} :
    (data' z L R).input i = true ↔ (¬headSize R ≤ i) ∧ Lift.stream z i = true := by
  rcases Nat.lt_or_ge i (headSize R) with lt | ge
  · have eq : (data' z L R).input i = Lift.stream z i := ite_eq_left lt
    exact ⟨fun yes => ⟨Nat.not_le_of_lt lt,eq.symm.trans yes⟩,fun h => eq.trans h.2⟩
  · have eq : (data' z L R).input i = false := ite_eq_right (Nat.not_lt_of_ge ge)
    exact ⟨fun yes => (Bool.false_ne_true (eq.symm.trans yes)).elim,fun h => (h.1 ge).elim⟩

variable {A : Type} {C : Ctx A} {L R n i : A → Nat}

theorem source_form (L : A → Nat) (r : Expr C R) (k : Var C i) :
    Holds C (fun _ z x => (data' z (L x) (R x)).input (i x) = true) :=
  (((header_form r).le k).not.and k.expr.bit).congr (fun _ _ _ => source_iff)

theorem initial_form (l : Var C L) (r : Var C R) (hn : Var C n) :
    Holds C (fun _ z x => Initial (data' z (L x) (R x)) (L x) (R x) (n x)) := by
  unfold Initial All
  refine (head_form R l.expr (Cursor.number C 0) (Cursor.number C 0)).and (Holds.and ?_ ?_)
  · apply r.upTo
    exact (flag_form (fun x => L x.1) r.prev.expr 0 (current C).expr).imp
      (state_form (fun x => R x.1) l.prev.expr (Cursor.number _ 0) (current C).expr)
  · apply r.upTo
    have a := (current C).expr
    refine Holds.and ?_ ((flag_form (fun x => L x.1) r.prev.expr 1 a).imp ?_)
    · apply hn.prev.upTo
      have k := current C.more
      let len := fun x : (A × Nat) × Nat => L x.1.1
      let rad := fun x : (A × Nat) × Nat => R x.1.1
      have ll := l.prev.prev.expr
      have rr := r.prev.prev.expr
      refine (k.lt hn.prev.prev).imp (Holds.and ?_ ?_)
      · exact (letter_form len rr a.prev (source_form len rr k)).imp
          (cell_form rad ll (Cursor.number _ 0) k.expr a.prev)
      · exact (letter_form len rr a.prev (guess_form rad ll k.expr)).imp
          (cell_form rad ll (Cursor.number _ 0) (hn.prev.prev.expr.add k.expr) a.prev)
    · apply l.prev.upTo
      have k := current C.more
      have nn := hn.prev.prev.expr
      exact ((nn.add nn).le k).imp
        (cell_form (fun x => R x.1.1) l.prev.prev.expr (Cursor.number _ 0) k.expr a.prev)

theorem good_form (l : Var C L) (r : Var C R) (hn : Var C n) :
    Holds C (fun _ z x => Good z (L x) (R x) (n x)) := by
  unfold Good All
  refine Holds.and ?_ ((initial_form l r hn).and ?_)
  · apply hn.below
    exact (guess_form (fun x => R x.1) l.prev.expr (current C).expr).falseBit
  · apply l.upTo
    have k := current C
    exact (k.lt l.prev).imp ((act_readable l.prev r.prev k).and (keep_readable l.prev r.prev k))

end PNP.Pure.Tape.TraceBound.Absent

#print axioms PNP.Pure.Tape.TraceBound.Absent.source_iff
#print axioms PNP.Pure.Tape.TraceBound.Absent.source_form
#print axioms PNP.Pure.Tape.TraceBound.Absent.initial_form
#print axioms PNP.Pure.Tape.TraceBound.Absent.good_form
