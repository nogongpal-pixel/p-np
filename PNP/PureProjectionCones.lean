import PNP.PureArityBarrier

/-!
# Ordered cones for an arbitrary finite Boolean predicate

The level with index i starts at positive points above i completed
descents. It ends at negative points above that start. Its last
negative cone is empty whenever one more descent is impossible.
No bound on the number of monotone gates is assumed.
-/

namespace PNP.Pure.Arity.Projection

open Tape

variable {n : Nat} {g : Word n → Bool} {A : Batch (Fin n)} {i j : Nat}
  {x y : Word n}

def Up (A : Batch (Fin n)) (x : Word n) :=
  ∃ u ∈ A, Sub u x

def Stable (g : Word n → Bool) :=
  ∀ x y : Word n, Same x y → g x = g y

def flip (g : Word n → Bool) : Word n → Bool := fun x => !g x

def pick (g : Word n → Bool) (A : Batch (Fin n)) :=
  (words n).filter fun x => g x && Cone.positive A x

def beginAt (g : Word n → Bool) : Nat → Batch (Fin n)
  | 0 => (words n).filter g
  | i+1 => pick g (pick (flip g) (beginAt g i))

def endAt (g : Word n → Bool) (i : Nat) := pick (flip g) (beginAt g i)

theorem flip_stable (h : Stable g) : Stable (flip g) :=
  fun u v eq => congrArg Bool.not (h u v eq)

theorem up_grows (h : Up A x) (le : Sub x y) : Up A y :=
  h.elim fun z hz => ⟨z,hz.1,fun a bit => le a (hz.2 a bit)⟩

theorem flip_true (b : Bool) : (!b) = true ↔ ¬ b = true := by
  cases b
  · exact ⟨fun _ h => (nomatch h),fun _ => rfl⟩
  · exact ⟨fun h => (nomatch h),fun h => (h rfl).elim⟩

theorem pick_iff (g : Word n → Bool) (A : Batch (Fin n)) (x : Word n) :
    x ∈ pick g A ↔ x ∈ words n ∧ g x = true ∧ Up A x :=
  (filtered _ _ _).trans
    ⟨fun h =>
      have hit := (and_bit _ _).mpr h.2
      ⟨h.1,hit.1,(Cone.positive_iff _ _).mp hit.2⟩,
     fun h => ⟨h.1,(and_bit _ _).mp ⟨h.2.1,(Cone.positive_iff _ _).mpr h.2.2⟩⟩⟩

theorem pick_here (h : Stable g) (yes : g x = true) (up : Up A x) : Up (pick g A) x :=
  (representatives x).elim fun v hv =>
    ⟨v,(pick_iff _ _ _).mpr ⟨hv.1,(h v x hv.2).trans yes,
      up_grows up (fun a bit => (hv.2 a).trans bit)⟩,
      fun a bit => (hv.2 a).symm.trans bit⟩

theorem start_here (h : Stable g) (yes : g x = true) : Up (beginAt g 0) x :=
  (representatives x).elim fun v hv =>
    ⟨v,(filtered _ _ _).mpr ⟨hv.1,(h v x hv.2).trans yes⟩,
      fun a bit => (hv.2 a).symm.trans bit⟩

theorem pick_below (h : Up (pick g A) x) : Up A x :=
  h.elim fun _ hz => up_grows ((pick_iff _ _ _).mp hz.1).2.2 hz.2

theorem start_hit (mem : x ∈ beginAt g i) : g x = true := by
  cases i with
  | zero => exact ((filtered _ _ _).mp mem).2
  | succ _ => exact ((pick_iff _ _ _).mp mem).2.1

theorem ends_before (h : Up (endAt g i) x) : Up (beginAt g i) x :=
  pick_below h

theorem ends_down (le : i ≤ j) (h : Up (endAt g j) x) : Up (endAt g i) x := by
  induction le with
  | refl => exact h
  | step _ ih => exact ih (pick_below (ends_before h))

theorem cross (lt : i < j) (h : Up (beginAt g j) x) : Up (endAt g i) x := by
  cases j with
  | zero => exact (Nat.not_lt_zero _ lt).elim
  | succ j => exact ends_down (Nat.le_of_lt_succ lt) (pick_below h)

theorem between_yes (stable : Stable g) (start : Up (beginAt g i) x)
    (no : ¬ Up (endAt g i) x) : g x = true := by
  cases h : g x with
  | false =>
    exact (no (pick_here (flip_stable stable) (congrArg Bool.not h) start)).elim
  | true => rfl

theorem split_at (g : Word n → Bool) (i : Nat) (x : Word n) :
    Up (endAt g i) x ∨ ¬ Up (endAt g i) x := by
  cases h : Cone.positive (endAt g i) x with
  | true => exact .inl ((Cone.positive_iff _ _).mp h)
  | false =>
    exact .inr fun yes => Bool.noConfusion (h.symm.trans ((Cone.positive_iff _ _).mpr yes))

theorem some_level (stable : Stable g) (yes : g x = true) (i : Nat)
    (last : ¬ Up (endAt g i) x) :
    ∃ j, j ≤ i ∧ Up (beginAt g j) x ∧ ¬Up (endAt g j) x := by
  induction i with
  | zero => exact ⟨0,Nat.le_refl _,start_here stable yes,last⟩
  | succ i ih =>
    exact (split_at g i x).elim
      (fun hit => ⟨i+1,Nat.le_refl _,pick_here stable yes hit,last⟩)
      (fun no => (ih no).elim fun j hj => ⟨j,Nat.le_succ_of_le hj.1,hj.2⟩)

end PNP.Pure.Arity.Projection

#print axioms PNP.Pure.Arity.Projection.flip_stable
#print axioms PNP.Pure.Arity.Projection.up_grows
#print axioms PNP.Pure.Arity.Projection.flip_true
#print axioms PNP.Pure.Arity.Projection.pick_iff
#print axioms PNP.Pure.Arity.Projection.pick_here
#print axioms PNP.Pure.Arity.Projection.start_here
#print axioms PNP.Pure.Arity.Projection.pick_below
#print axioms PNP.Pure.Arity.Projection.start_hit
#print axioms PNP.Pure.Arity.Projection.ends_before
#print axioms PNP.Pure.Arity.Projection.ends_down
#print axioms PNP.Pure.Arity.Projection.cross
#print axioms PNP.Pure.Arity.Projection.between_yes
#print axioms PNP.Pure.Arity.Projection.split_at
#print axioms PNP.Pure.Arity.Projection.some_level
