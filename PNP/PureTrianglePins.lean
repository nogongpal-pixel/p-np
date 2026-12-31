import PNP.PureTriangleRead

/-!
# The comparison matrix has distinct rows and columns

For each original coordinate, fixed input pins before and after the
entire cut interval recover the row and column bits. This even holds
when the two compared encodings have different diagonal conventions.
-/

namespace PNP.Pure.Tape.Triangle

open PNP.Pure.Tape.Lift

variable {k : Nat}

theorem row_pin (i : Fin k) :
    ∃ p : Fin (N k), p.val < a k ∧ ∀ β (x y : Word k), U β x y p = x i := by
  let r := 3*(3*i.val)+1
  have within : 3*i.val < 3*(k+1) :=
    Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_lt i.isLt) (by decide)
  have pos : r < 9*(k+1) := Nat.lt_of_lt_of_eq
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 3) (3*(3*i.val)))
      (Nat.mul_le_mul_left 3 within)) (product 3 3 _)
  have low : 3*r+1 < a k := Nat.lt_of_lt_of_eq
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 3) (3*r))
      (Nat.mul_le_mul_left 3 pos)) (product 3 9 _)
  have inside := Nat.lt_of_lt_of_le low (Nat.le_trans (Nat.le_add_right _ _) (region k))
  refine ⟨⟨3*r+1,inside⟩,low,?_⟩
  intro β x y
  have start : 3*i.val < 6*(k+1) := group_bound (Nat.le_of_lt i.isLt) 0 (by decide)
  have info : label β x (3*i.val) = parts (x i) hole 0 := label_at _ _ i.isLt 0 (by decide)
  have bit : layout β x y r = x i :=
    (front_digit β x y start 1 (by decide)).trans (congrArg (fun d => digit d 1) info)
  have coord := at_triple r 1 (by decide)
  refine (outer_digit β x y _).trans ?_
  change digit (fixed (layout β x y (Lift.index (3*r+1)))) (slot (3*r+1)) = _
  rw [coord.1,coord.2,bit]
  rfl

theorem column_pin (i : Fin k) :
    ∃ q : Fin (N k), a k + J k ≤ q.val ∧ ∀ β (x y : Word k), U β x y q = y i := by
  let d := 3*(3*i.val+2)
  let r := minus (36*(k+1)) d
  have group : 3*i.val+2 < 3*(k+1) := full_tag (Nat.le_refl _) (Nat.lt_succ_of_lt i.isLt)
  have low : d ≤ 9*(k+1) := Nat.le_trans (Nat.mul_le_mul_left 3 (Nat.le_of_lt group))
    (Nat.le_of_eq (product 3 3 _))
  obtain ⟨high,inside,_⟩ := mirror (d := d) (Nat.zero_lt_succ _) low
  have endBand : a k + J k ≤ 3*r :=
    Nat.le_trans (Nat.le_of_eq ((endpoint k).trans (product 3 27 _).symm))
      (Nat.mul_le_mul_left 3 high)
  have room : 3*r < N k := Nat.mul_lt_mul_of_pos_left inside (by decide : 0 < 3)
  refine ⟨⟨3*r,room⟩,endBand,?_⟩
  intro β x y
  have bit : layout β x y r = !(y i) :=
    (in_word (W β x y) inside).symm.trans (rear_read β x y i.isLt)
  have coord : slot (3*r) = 0 := (at_triple r 0 (by decide)).2
  refine (outer_digit β x y _).trans ?_
  change digit (fixed (layout β x y (Lift.index (3*r)))) (slot (3*r)) = _
  rw [index_mul,coord,bit]
  cases y i <;> rfl

theorem recover {β γ : Bool} {x y u v : Word k} (same : Same (U β x y) (U γ u v)) :
    Same x u ∧ Same y v :=
  ⟨fun i => (row_pin i).elim fun p hp =>
    (hp.2 β x y).symm.trans ((same p).trans (hp.2 γ u v)),
   fun i => (column_pin i).elim fun q hq =>
    (hq.2 β x y).symm.trans ((same q).trans (hq.2 γ u v))⟩

end PNP.Pure.Tape.Triangle

#print axioms PNP.Pure.Tape.Triangle.row_pin
#print axioms PNP.Pure.Tape.Triangle.column_pin
#print axioms PNP.Pure.Tape.Triangle.recover
