import PNP.PureProjectionCones

/-!
# A nonempty negative cone exhibits a chain of descents
-/

namespace PNP.Pure.Arity.Projection

open Tape

variable {n k q a b i j K : Nat} {g : Word n → Bool}
  {f : Word n → Prop} {x y : Word n}

def extendPath (X : Nat → Word n) (k : Nat) (y : Word n) (i : Nat) :=
  if i ≤ k then X i else y

theorem earlier (X : Nat → Word n) (le : i ≤ k) (y : Word n) :
    extendPath X k y i = X i := ite_eq_left le

theorem latest (X : Nat → Word n) (k : Nat) (y : Word n) :
    extendPath X k y (k+1) = y := ite_eq_right (Nat.not_succ_le_self _)

theorem one_more {X : Nat → Word n} (steps : Drops f X k)
    (start : Sub (X k) x) (le : Sub x y) (yes : f x) (no : ¬f y) :
    Drops f (extendPath X k y) (k+1) := by
  intro i low
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ low) with lt | eq
  · have prev := steps i lt
    rw [earlier X (Nat.le_of_lt lt), earlier X lt]
    exact prev
  · cases eq
    rw [earlier X (Nat.le_refl _), latest]
    exact ⟨x,start,le,yes,no⟩

theorem descends (label : ∀ u, f u ↔ g u = true) (hit : Up (endAt g i) x) :
    ∃ X, Drops f X (i+1) ∧ Sub (X (i+1)) x := by
  induction i generalizing x with
  | zero =>
    obtain ⟨v,mark,le⟩ := hit
    obtain ⟨_,off,z,mem,up⟩ := (pick_iff _ _ _).mp mark
    have no : ¬f v := fun h => (flip_true _).mp off ((label v).mp h)
    have yes := (label z).mpr (start_hit mem)
    let X := fun _ : Nat => z
    have empty : Drops f X 0 := fun _ h => (Nat.not_lt_zero _ h).elim
    exact ⟨_,one_more empty (fun _ a => a) up yes no,(latest X _ _).symm ▸ le⟩
  | succ i ih =>
    obtain ⟨v,mark,le⟩ := hit
    obtain ⟨_,off,z,mem,up⟩ := (pick_iff _ _ _).mp mark
    have no : ¬f v := fun h => (flip_true _).mp off ((label v).mp h)
    have yes := (label z).mpr (start_hit mem)
    obtain ⟨X,steps,prev⟩ := ih ((pick_iff _ _ _).mp mem).2.2
    exact ⟨_,one_more steps prev up yes no,(latest X _ _).symm ▸ le⟩

def Capacity (f : Word n → Prop) (K b : Nat) :=
  ∀ X k, Drops f X k → k+K ≤ K*b

theorem empty_last (label : ∀ u, f u ↔ g u = true) (cap : Capacity f K b)
    (last : i+1 = b) (t : Nat) (x : Word n) : ¬ Up (endAt g (K*i+t)) x := by
  intro hit
  obtain ⟨X,steps,_⟩ := descends label hit
  have high := cap X _ steps
  have low : K*i+K < K*i+t+1+K :=
    Nat.add_lt_add_right (Nat.lt_succ_of_le (Nat.le_add_right _ _)) _
  exact Nat.not_le_of_lt low (Nat.le_trans high (Nat.le_of_eq (congrArg (K*·) last.symm)))

theorem first_level (stable : Stable g) (label : ∀ u, f u ↔ g u = true)
    (nonzero : 0 < K) (positive : 0 < b) (cap : Capacity f K b) (yes : f x) :
    ∃ t, t < K*b ∧ Up (beginAt g t) x ∧ ¬Up (endAt g t) x := by
  cases b with
  | zero => exact (Nat.lt_irrefl 0 positive).elim
  | succ b =>
    have last : ¬Up (endAt g (K*b)) x := empty_last label cap rfl 0 x
    obtain ⟨t,le,start,no⟩ := some_level stable ((label x).mp yes) (K*b) last
    exact ⟨t,Nat.lt_of_le_of_lt le (Nat.lt_add_of_pos_right nonzero),start,no⟩

end PNP.Pure.Arity.Projection

#print axioms PNP.Pure.Arity.Projection.earlier
#print axioms PNP.Pure.Arity.Projection.latest
#print axioms PNP.Pure.Arity.Projection.one_more
#print axioms PNP.Pure.Arity.Projection.descends
#print axioms PNP.Pure.Arity.Projection.empty_last
#print axioms PNP.Pure.Arity.Projection.first_level
