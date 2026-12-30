import PNP.PureBalanceLayer

/-!
# Pointwise distinct representatives at a common weight

Equality as functions need never be inferred from pointwise agreement.
A single layer admits a monotone test for the complement of every pin.
-/

namespace PNP.Pure.Balance

open Tape Cycle

variable {n i : Nat} {x y : Word n} {l r : Batch (Fin n)}

def Unique : Batch (Fin n) → Prop
  | [] => True
  | a :: rest => (∀ b ∈ rest, ¬Same a b) ∧ Unique rest

def Avoids (l r : Batch (Fin n)) := ∀ a ∈ l, ∀ b ∈ r, ¬Same a b

theorem Unique.join (a : Unique l) (b : Unique r) (cross : Avoids l r) :
    Unique (l ++ r) := by
  induction l with
  | nil => exact b
  | cons x l ih =>
    exact ⟨fun y mem => (Catalogue.split_mem mem).elim (a.1 y) (cross x (.head _) y),
      ih a.2 fun z hz => cross z (.tail _ hz)⟩

theorem ends_equal {a b : Bool} (agree : Same (snoc x a) (snoc y b)) : a = b :=
  (snoc_end x a).symm.trans <| (agree _).trans (snoc_end y b)

theorem starts_equal {a b : Bool} (agree : Same (snoc x a) (snoc y b)) : Same x y :=
  fun j => (snoc_start x a j.val j.isLt).symm.trans <|
    (agree _).trans (snoc_start y b j.val j.isLt)

theorem Unique.extend (a : Unique l) (v : Bool) :
    Unique (l.map (fun x => snoc x v)) := by
  induction l with
  | nil => exact True.intro
  | cons x l ih =>
    refine ⟨?_, ih a.2⟩
    intro y mem eq
    obtain ⟨z, hz, defY⟩ := map_back _ _ mem
    subst y
    exact a.1 z hz (starts_equal eq)

theorem avoids_ends (l : Batch (Fin n)) :
    Avoids (l.map (fun x => snoc x false)) (l.map (fun x => snoc x true)) := by
  intro x hx y hy eq
  obtain ⟨_,_,ex⟩ := map_back _ _ hx
  obtain ⟨_,_,ey⟩ := map_back _ _ hy
  subst x
  subst y
  exact nomatch ends_equal eq

theorem unique_words (n : Nat) : Unique (words n) := by
  induction n with
  | zero => exact ⟨fun _ h => (nomatch h), True.intro⟩
  | succ _ ih => exact (ih.extend false).join (ih.extend true) (avoids_ends _)

theorem Unique.filter (a : Unique l) (g : Word n → Bool) : Unique (pick g l) := by
  induction l with
  | nil => exact True.intro
  | cons x l ih =>
    by_cases ok : g x = true
    · have eq : pick g (x::l) = x :: pick g l := ite_eq_left ok
      rw [eq]
      exact ⟨fun b hb => a.1 b (picked hb).1, ih a.2⟩
    · have eq : pick g (x::l) = pick g l := ite_eq_right ok
      exact eq.symm ▸ ih a.2

theorem unique_layer (n : Nat) : Unique (layer n) :=
  (unique_words n).filter _

theorem aligned (hx : wt x = i) (hy : wt y = i) (xy : Sub x y) : Same x y := by
  intro j
  obtain ⟨g, ⟨_, _, test⟩, eq⟩ := on_layer (index n) (.inv j (.output none)) i
  have low : g x = !(x j) := eq x hx
  have high : g y = !(y j) := eq y hy
  have flipped : (!x j) = true → (!y j) = true :=
    fun yes => high.symm.trans (test.increasing xy (low.trans yes))
  have passed := xy j
  cases a : x j <;> cases b : y j
  · rfl
  · rw [a,b] at flipped
    exact flipped rfl
  · rw [a,b] at passed
    exact (passed rfl).symm
  · rfl

end PNP.Pure.Balance

#print axioms PNP.Pure.Balance.unique_words
#print axioms PNP.Pure.Balance.unique_layer
#print axioms PNP.Pure.Balance.aligned
