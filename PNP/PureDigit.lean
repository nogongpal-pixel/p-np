import PNP.PureDigitPlace

/-!
# Addition, multiplication and input access for location expressions

Natural values are not truncated. A product equal to a valid position
need not have two valid factors. The zero-factor branch tests each factor
at zero without requiring the other to fit in a register.
-/

namespace PNP.Pure.Tape.Cursor

variable {k : Nat} {f g : Store → Nat}

theorem Term.add (a : Term k f) (b : Term k g) : Term k (fun e => f e + g e) := by
  refine ⟨fun e i v hi => add_eq (a.stable e i v hi) (b.stable e i v hi),?_⟩
  intro l lo j hj
  have test := reg_add (Nat.lt_succ_of_lt (Nat.lt_succ_self l)) (Nat.lt_succ_self _)
    (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hj))
  apply ((a.weaken lo).pair (b.weaken lo) hj Nat.add test).congr
  intro n _ e valid
  constructor
  · intro h
    have lim := Nat.le_trans (Nat.le_of_eq h) (valid j hj)
    exact ⟨Nat.le_trans (Nat.le_add_right _ _) lim,Nat.le_trans (Nat.le_add_left _ _) lim,h⟩
  · exact fun h => h.2.2

theorem Digit.zero_product {x y : Nat} (z : x = 0 ∨ y = 0) : x * y = 0 :=
  z.elim (fun a => (congrArg (fun v => v * y) a).trans (Nat.zero_mul y))
    (fun b => (congrArg (fun v => x * v) b).trans (Nat.mul_zero x))

theorem Digit.product {n x y r : Nat} (hr : r ≤ n) :
    x * y = r ↔ ((x = 0 ∨ y = 0) ∧ r = 0) ∨ (x ≤ n ∧ y ≤ n ∧ x * y = r) := by
  constructor
  · intro h
    cases Nat.decEq x 0 with
    | isTrue zx => exact .inl ⟨.inl zx,h.symm.trans (zero_product (.inl zx))⟩
    | isFalse nx =>
      cases Nat.decEq y 0 with
      | isTrue zy => exact .inl ⟨.inr zy,h.symm.trans (zero_product (.inr zy))⟩
      | isFalse ny =>
        have lim := Nat.le_trans (Nat.le_of_eq h) hr
        exact .inr ⟨Nat.le_trans (Nat.le_mul_of_pos_right x (Nat.pos_of_ne_zero ny)) lim,
          Nat.le_trans (Nat.le_mul_of_pos_left y (Nat.pos_of_ne_zero nx)) lim,h⟩
  · exact fun h => h.elim (fun z => (zero_product z.1).trans z.2.symm) (fun p => p.2.2)

theorem Term.mul (a : Term k f) (b : Term k g) : Term k (fun e => f e * g e) := by
  refine ⟨fun e i v hi => ?_,?_⟩
  · rw [a.stable e i v hi,b.stable e i v hi]
  intro l lo j hj
  have test := reg_mul (Nat.lt_succ_of_lt (Nat.lt_succ_self l)) (Nat.lt_succ_self _)
    (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hj))
  have pair := (a.weaken lo).pair (b.weaken lo) hj Nat.mul test
  have zero := ((a.weaken lo).zeroTest.or (b.weaken lo).zeroTest).and (reg_zero hj)
  exact (zero.or pair).congr fun _ _ _ valid => Digit.product (valid j hj)

theorem Term.bit (a : Term k f) : Checks k (fun _ x e => Lift.stream x (f e) = true) := by
  have read := a.observe (fun _ x v => Lift.stream x v = true) (reg_bit (Nat.lt_succ_self k))
  apply read.congr
  intro n x e _
  constructor
  · intro h
    cases Nat.lt_or_ge (f e) n with
    | inl lt => exact ⟨Nat.le_of_lt lt,h⟩
    | inr ge =>
      have no : Lift.stream x (f e) = false := dite_eq_right (Nat.not_lt_of_ge ge)
      exact False.elim (Bool.false_ne_true (no.symm.trans h))
  · exact And.right

theorem Term.endAt (a : Term k f) : Checks k (fun n _ e => f e = n) :=
  (a.observe (fun n _ v => v = n) (reg_end (Nat.lt_succ_self k))).congr
    fun _ _ _ _ => ⟨fun h => ⟨Nat.le_of_eq h,h⟩,And.right⟩

end PNP.Pure.Tape.Cursor

#print axioms PNP.Pure.Tape.Cursor.Term.add
#print axioms PNP.Pure.Tape.Cursor.Digit.zero_product
#print axioms PNP.Pure.Tape.Cursor.Digit.product
#print axioms PNP.Pure.Tape.Cursor.Term.mul
#print axioms PNP.Pure.Tape.Cursor.Term.bit
#print axioms PNP.Pure.Tape.Cursor.Term.endAt
