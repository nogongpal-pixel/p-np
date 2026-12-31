import PNP.PureTriangleRead

/-!
# The first differing bit determines the entry

Words are read from position zero. A greater row has a one and a zero
in the column at the first disagreement. An equal pair encounters the
special triple that fixes the diagonal to β.
-/

namespace PNP.Pure.Tape.Triangle

open PNP.Pure.Tape.Lift

variable {k : Nat} {x y : Word k}

def LexGT (x y : Word k) :=
  ∃ i : Fin k, x i = true ∧ y i = false ∧
    ∀ j : Fin k, j.val < i.val → x j = y j

theorem lex_cases (x y : Word k) : LexGT x y ∨ Same x y ∨ LexGT y x := by
  have check : ∀ n, n ≤ k →
      LexGT x y ∨ (∀ j : Fin k, j.val < n → x j = y j) ∨ LexGT y x := by
    intro n
    induction n with
    | zero => exact fun _ => .inr (.inl (fun j lt => False.elim (Nat.not_lt_zero _ lt)))
    | succ n ih =>
      intro le
      rcases ih (Nat.le_of_succ_le le) with above | agree | below
      · exact .inl above
      · let i : Fin k := ⟨n,le⟩
        by_cases eq : x i = y i
        · exact .inr (.inl (fun j lt =>
            (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt)).elim (agree j)
              fun same => (show j = i from Fin.ext same).symm ▸ eq))
        · have disjoint : ∀ a b : Bool, a ≠ b →
              (a = true ∧ b = false) ∨ (b = true ∧ a = false)
            | true, false, _ => .inl ⟨rfl,rfl⟩
            | false, true, _ => .inr ⟨rfl,rfl⟩
            | false, false, ne | true, true, ne => False.elim (ne rfl)
          exact (disjoint _ _ eq).elim (fun h => .inl ⟨i,h.1,h.2,agree⟩)
            fun h => .inr (.inr ⟨i,h.1,h.2,fun j lt => (agree j lt).symm⟩)
      · exact .inr (.inr below)
  exact (check k (Nat.le_refl _)).elim Or.inl fun rest =>
    .inr (rest.elim (fun eq => .inl (fun i => eq i i.isLt)) Or.inr)

theorem skip_tags (u : Lift.Stream) (e : Bool) (p q : Nat)
    (before : ∀ j, j < p → valid (tag u (3*j)) = true) :
    tagsFrom u e 0 (p+q) = tagsFrom u e p q := by
  induction p generalizing q with
  | zero => rw [Nat.zero_add]
  | succ p ih =>
    rw [Nat.succ_add]
    exact (ih (q+1) (fun _ lt => before _ (Nat.lt_succ_of_lt lt))).trans
      (ite_eq_left (before p (Nat.lt_succ_self _)))

theorem matching_tag (β : Bool) {i : Nat} (low : i < k) (eq : x ⟨i,low⟩ = y ⟨i,low⟩) :
    valid (tag (stream (inner β x y)) (3*i)) = true := by
  rw [pair_tag _ _ _ low,eq]
  cases y ⟨i,low⟩ <;> rfl

theorem tie (β e : Bool) (same : Same x y) :
    tagsFrom (stream (inner β x y)) e 0 (k+1) = β := by
  have agree := fun j lt => matching_tag β (x := x) (y := y) (i := j) lt (same _)
  refine (skip_tags _ _ k 1 agree).trans ?_
  change (if valid (tag (stream (inner β x y)) (3*k)) then e
    else Lift.high (tag (stream (inner β x y)) (3*k))) = β
  rw [tie_tag]
  cases β <;> rfl

theorem decisive (β e : Bool) (i : Fin k)
    (early : ∀ j : Fin k, j.val < i.val → x j = y j) (ne : x i ≠ y i) :
    tagsFrom (stream (inner β x y)) e 0 (k+1) = x i := by
  have before : ∀ j, j < i.val → valid (tag (stream (inner β x y)) (3*j)) = true :=
    fun j lt => matching_tag β (i := j) (Nat.lt_trans lt i.isLt) (early _ lt)
  obtain ⟨r,eq⟩ := difference i.isLt
  have count : k+1 = i.val+(r+1+1) :=
    congrArg Nat.succ (eq.trans (Nat.succ_add _ _))
  have bad : ∀ a b : Bool, a ≠ b → valid (a,!b,false) ≠ true ∧ Lift.high (a,!b,false) = a
    | false, true, _ | true, false, _ => ⟨fun h => (nomatch h),rfl⟩
    | true, true, h | false, false, h => False.elim (h rfl)
  refine (congrArg (tagsFrom (stream (inner β x y)) e 0) count).trans
    ((skip_tags _ _ _ _ before).trans ?_)
  have tagEq := pair_tag β x y i.isLt
  have reject : valid (tag (stream (inner β x y)) (3*i.val)) ≠ true :=
    fun h => (bad _ _ ne).1 ((congrArg valid tagEq).symm.trans h)
  exact (ite_eq_right reject).trans ((congrArg Lift.high tagEq).trans (bad _ _ ne).2)

theorem LexGT.entries (gt : LexGT x y) (β e f : Bool) :
    tagsFrom (stream (inner β x y)) e 0 (k+1) = true ∧
    tagsFrom (stream (inner β y x)) f 0 (k+1) = false := by
  obtain ⟨i,on,off,early⟩ := gt
  have ne : x i ≠ y i := fun eq => Bool.false_ne_true (off.symm.trans (eq.symm.trans on))
  exact ⟨(decisive β e i early ne).trans on,
    (decisive β f i (fun j lt => (early j lt).symm) (Ne.symm ne)).trans off⟩

theorem tags_iff (β e : Bool) (x y : Word k) :
    tagsFrom (stream (inner β x y)) e 0 (k+1) = true ↔
      LexGT x y ∨ (Same x y ∧ β = true) := by
  constructor
  · intro yes
    rcases lex_cases x y with gt | same | lt
    · exact .inl gt
    · exact .inr ⟨same,(tie β e same).symm.trans yes⟩
    · exact False.elim (Bool.false_ne_true ((lt.entries β e e).2.symm.trans yes))
  · intro h
    exact h.elim (fun gt => (gt.entries β e e).1) fun yes => (tie β e yes.1).trans yes.2

theorem tags_identify (β e f : Bool) (x y : Word k)
    (xy : tagsFrom (stream (inner β x y)) e 0 (k+1) = true ↔ β = true)
    (yx : tagsFrom (stream (inner β y x)) f 0 (k+1) = true ↔ β = true) : Same x y := by
  rcases lex_cases x y with gt | same | lt
  · have pair := gt.entries β e f
    exact False.elim (Bool.false_ne_true (pair.2.symm.trans (yx.mpr (xy.mp pair.1))))
  · exact same
  · have pair := lt.entries β f e
    exact False.elim (Bool.false_ne_true (pair.2.symm.trans (xy.mpr (yx.mp pair.1))))

end PNP.Pure.Tape.Triangle

#print axioms PNP.Pure.Tape.Triangle.lex_cases
#print axioms PNP.Pure.Tape.Triangle.skip_tags
#print axioms PNP.Pure.Tape.Triangle.matching_tag
#print axioms PNP.Pure.Tape.Triangle.tie
#print axioms PNP.Pure.Tape.Triangle.decisive
#print axioms PNP.Pure.Tape.Triangle.LexGT.entries
#print axioms PNP.Pure.Tape.Triangle.tags_iff
#print axioms PNP.Pure.Tape.Triangle.tags_identify
