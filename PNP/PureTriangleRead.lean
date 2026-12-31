import PNP.PureTriangleData

/-!
# Reading the comparison word

Each of the first k groups contributes the three bits xᵢ, !yᵢ, false.
The following group contributes β, β, false and is always invalid.
A malformed triple therefore stops the innermost interpretation
before the original verifier's answer can affect the comparison.
-/

namespace PNP.Pure.Tape.Triangle

open PNP.Pure.Tape.Lift

variable {k i j r : Nat} (β : Bool) (x y : Word k)

theorem parts_valid (u : Bool) (v : Tag) (h : valid v = true) :
    ∀ r, valid (parts u v r) = true
  | 0 => by cases u <;> rfl
  | 1 => h
  | _+2 => rfl

theorem label_valid (j : Nat) : valid (label β x j) = true := by
  unfold label
  by_cases h : Lift.index j < k
  · rw [dite_eq_left h]
    exact parts_valid _ _ rfl _
  · rw [dite_eq_right h]
    by_cases eq : Lift.index j = k
    · rw [ite_eq_left eq]
      exact parts_valid _ _ (by cases β <;> rfl) _
    · rw [ite_eq_right eq]
      rfl

theorem label_at (h : i < k) (r : Nat) (hr : r < 3) :
    label β x (3*i+r) = parts (x ⟨i,h⟩) hole r := by
  have coord := at_triple i r hr
  unfold label
  rw [coord.1,coord.2,dite_eq_left h]

theorem label_last (r : Nat) (hr : r < 3) :
    label β x (3*k+r) = parts β (fixed β) r := by
  have coord := at_triple k r hr
  unfold label
  rw [coord.1,coord.2,dite_eq_right (Nat.lt_irrefl _),ite_eq_left rfl]

theorem front_bound (low : i < 6*(k+1)) (hr : r < 3) : 3*i+r < 18*(k+1) :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr (3*i))
    (Nat.le_trans (Nat.mul_le_mul_left 3 low) (Nat.le_of_eq (product 3 6 _)))

theorem front_digit (low : i < 6*(k+1)) (r : Nat) (hr : r < 3) :
    layout β x y (3*i+r) = digit (label β x i) r := by
  have coord := at_triple i r hr
  unfold layout
  rw [ite_eq_left (front_bound low hr),coord.1,coord.2]

theorem front_tag (low : i < 6*(k+1)) :
    tag (stream (W β x y)) (3*i) = label β x i := by
  have inside : 3*i+2 < 36*(k+1) := Nat.lt_of_lt_of_le
    (front_bound low (by decide : 2 < 3)) (Nat.mul_le_mul_right _ (by decide : 18 ≤ 36))
  refine (cut_tag (layout β x y) inside).trans ?_
  change (layout β x y (3*i+0),layout β x y (3*i+1),layout β x y (3*i+2)) = _
  rw [front_digit _ _ _ low 0 (by decide),front_digit _ _ _ low 1 (by decide),
    front_digit _ _ _ low 2 (by decide)]
  rfl

theorem mirror {d : Nat} (positive : 0 < d) (low : d ≤ 9*(k+1)) :
    let j := minus (36*(k+1)) d
    27*(k+1) ≤ j ∧ j < 36*(k+1) ∧ minus (36*(k+1)) j = d := by
  have big := Nat.le_trans low (Nat.mul_le_mul_right (k+1) (by decide : 9 ≤ 36))
  obtain ⟨j,eq⟩ := difference big
  have target : minus (36*(k+1)) d = j :=
    (congrArg (fun n => minus n d) eq).trans (minus_left _ _)
  have high : 27*(k+1) ≤ j := Nat.le_of_not_lt fun lt =>
    Nat.not_lt_of_ge (Nat.le_of_eq ((combined 9 27 (k+1)).trans eq))
      (Nat.add_lt_add_of_le_of_lt low lt)
  dsimp only
  rw [target]
  exact ⟨high,Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_left positive) eq.symm,
    (congrArg (fun n => minus n j) eq).trans (minus_right _ _)⟩

theorem rear_read (h : i < k) :
    stream (W β x y) (minus (36*(k+1)) (3*(3*i+2))) = !(y ⟨i,h⟩) := by
  have group : 3*i+2 < 3*(k+1) := full_tag (Nat.le_refl _) (Nat.lt_succ_of_lt h)
  have low : 3*(3*i+2) ≤ 9*(k+1) :=
    Nat.le_trans (Nat.mul_le_mul_left 3 (Nat.le_of_lt group)) (Nat.le_of_eq (product 3 3 _))
  obtain ⟨start,inside,rev⟩ := mirror (d := 3*(3*i+2)) (Nat.zero_lt_succ _) low
  have past := Nat.le_trans (Nat.mul_le_mul_right (k+1) (by decide : 18 ≤ 27)) start
  refine (in_word (W β x y) inside).trans ?_
  change layout β x y (minus (36*(k+1)) (3*(3*i+2))) = _
  unfold layout
  rw [ite_eq_right (Nat.not_lt_of_ge past),ite_eq_right (Nat.not_lt_of_ge start),rev]
  have outerSlot : slot (3*(3*i+2)) = 0 := (at_triple _ 0 (by decide)).2
  have innerCoord := at_triple i 2 (by decide)
  unfold rear
  rw [ite_eq_left outerSlot,index_mul,ite_eq_left innerCoord.2,innerCoord.1,dite_eq_left h]

def inner : Word (6*(k+1)) :=
  takeWord (emitted (36*(k+1)) (stream (W β x y))) _

theorem inner_at (j : Nat) (low : j < 6*(k+1)) :
    stream (inner β x y) j =
      select (label β x j) (stream (W β x y) (minus (36*(k+1)) (3*(j+1)))) :=
  (in_word (inner β x y) low).trans
    (congrArg (fun t => select t (stream (W β x y) (minus (36*(k+1)) (3*(j+1)))))
      (front_tag β x y low))

theorem group_bound (hi : i ≤ k) (r : Nat) (hr : r < 3) :
    3*i+r < 6*(k+1) :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr (3*i))
    (Nat.le_trans (Nat.mul_le_mul_left 3 (Nat.succ_le_succ hi))
      (Nat.mul_le_mul_right _ (by decide : 3 ≤ 6)))

theorem pair_tag (h : i < k) :
    tag (stream (inner β x y)) (3*i) = (x ⟨i,h⟩,!(y ⟨i,h⟩),false) := by
  have room := group_bound (Nat.le_of_lt h)
  change (stream (inner β x y) (3*i+0),stream (inner β x y) (3*i+1),
    stream (inner β x y) (3*i+2)) = _
  rw [inner_at _ _ _ _ (room 0 (by decide)),inner_at _ _ _ _ (room 1 (by decide)),
    inner_at _ _ _ _ (room 2 (by decide)),label_at _ _ h 0 (by decide),
    label_at _ _ h 1 (by decide),label_at _ _ h 2 (by decide)]
  dsimp only [parts]
  rw [fixed_read,hole_read,fixed_read]
  exact congrArg (fun v => (x ⟨i,h⟩,v,false)) (rear_read β x y h)

theorem tie_tag : tag (stream (inner β x y)) (3*k) = (β,β,false) := by
  have room := group_bound (Nat.le_refl k)
  change (stream (inner β x y) (3*k+0),stream (inner β x y) (3*k+1),
    stream (inner β x y) (3*k+2)) = _
  rw [inner_at _ _ _ _ (room 0 (by decide)),inner_at _ _ _ _ (room 1 (by decide)),
    inner_at _ _ _ _ (room 2 (by decide)),label_last _ _ 0 (by decide),
    label_last _ _ 1 (by decide),label_last _ _ 2 (by decide)]
  dsimp only [parts]
  rw [fixed_read,fixed_read,fixed_read]

variable {Q Γ : Type} {T : Nat → Nat} {V : Family}

theorem result_inner (M : Machine Q Γ) (poly : Poly T) (decides : M.Decides T V)
    (β : Bool) (x y : Word k) :
    (M₂ M).result (W β x y) (T₂ T (36*(k+1))) =
      (machine M).result (inner β x y) (clock T (6*(k+1))) := by
  have len : 36*(k+1) = 6*(6*(k+1))+0 := (product 6 6 _).symm
  have eq := (semantics (machine M) (clock_poly poly) (lifted M poly decides)
    (W β x y) (k := 6*(k+1)) (d := 0) len (by decide)).2
  refine eq.trans ?_
  unfold meaning
  have ok : ∀ i, 0 ≤ i → i < 0+6*(k+1) →
      valid (tag (stream (W β x y)) (3*i)) = true := by
    intro i _ lt
    rw [front_tag _ _ _ (Nat.lt_of_lt_of_eq lt (Nat.zero_add _))]
    exact label_valid _ _ _
  exact (legal _ _ _ _ ok).trans (ite_eq_left rfl)

theorem reduce_to_tags (M : Machine Q Γ) (poly : Poly T) (decides : M.Decides T V)
    (β : Bool) (x y : Word k) :
    ∃ e : Bool, H M T (N k) (U β x y) ↔
      tagsFrom (stream (inner β x y)) e 0 (k+1) = true :=
  have eq := (semantics M poly decides (inner β x y)
    (k := k+1) (d := 0) rfl (by decide)).2
  ⟨_,(expose M poly decides (W β x y)).trans
    (bit_congr ((result_inner M poly decides β x y).trans eq))⟩

end PNP.Pure.Tape.Triangle

#print axioms PNP.Pure.Tape.Triangle.parts_valid
#print axioms PNP.Pure.Tape.Triangle.label_valid
#print axioms PNP.Pure.Tape.Triangle.label_at
#print axioms PNP.Pure.Tape.Triangle.label_last
#print axioms PNP.Pure.Tape.Triangle.front_bound
#print axioms PNP.Pure.Tape.Triangle.front_digit
#print axioms PNP.Pure.Tape.Triangle.front_tag
#print axioms PNP.Pure.Tape.Triangle.mirror
#print axioms PNP.Pure.Tape.Triangle.rear_read
#print axioms PNP.Pure.Tape.Triangle.inner_at
#print axioms PNP.Pure.Tape.Triangle.group_bound
#print axioms PNP.Pure.Tape.Triangle.pair_tag
#print axioms PNP.Pure.Tape.Triangle.tie_tag
#print axioms PNP.Pure.Tape.Triangle.result_inner
#print axioms PNP.Pure.Tape.Triangle.reduce_to_tags
