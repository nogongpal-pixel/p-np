import PNP.PureBalanceDistinct
import PNP.PureBalanceChoice

/-!
# Disjoint samples without repetition

Each original point is considered at most once. The upward closure
of the first sample separates it from the second on this layer.
-/

namespace PNP.Pure.Balance

open Tape Cycle Catalogue

variable {n i p k : Nat} {xs ys : Batch (Fin n)} {a b : Word n}
variable {pairs : List (Duo (Fin n))}

structure Clean (xs : Batch (Fin n)) (pairs : List (Duo (Fin n))) : Prop where
  fromLeft : ∀ x ∈ lhs pairs, x ∈ xs
  fromRight : ∀ y ∈ rhs pairs, y ∈ xs
  leftOnce : Unique (lhs pairs)
  rightOnce : Unique (rhs pairs)
  disjoint : Avoids (lhs pairs) (rhs pairs)

theorem empty (l : Batch (Fin n)) : Clean l [] :=
  ⟨fun _ h => (nomatch h), fun _ h => (nomatch h), True.intro, True.intro,
    fun _ h => nomatch h⟩

theorem Clean.add (s : Clean xs pairs)
    (ma : a ∈ ys) (mb : b ∈ ys) (all : ∀ c ∈ xs, c ∈ ys)
    (ab : ¬Same a b) (na : ∀ c ∈ xs, ¬Same a c) (nb : ∀ c ∈ xs, ¬Same b c) :
    Clean ys ((a,b)::pairs) := by
  constructor
  · intro x hx
    cases hx with
    | head => exact ma
    | tail _ h => exact all _ (s.fromLeft _ h)
  · intro y hy
    cases hy with
    | head => exact mb
    | tail _ h => exact all _ (s.fromRight _ h)
  · exact ⟨fun c h => na c (s.fromLeft c h), s.leftOnce⟩
  · exact ⟨fun c h => nb c (s.fromRight c h), s.rightOnce⟩
  · intro x hx y hy same
    cases hx with
    | head =>
      cases hy with
      | head => exact ab same
      | tail _ h => exact na y (s.fromRight y h) same
    | tail _ h =>
      cases hy with
      | head => exact nb x (s.fromLeft x h) fun j => (same j).symm
      | tail _ h' => exact s.disjoint x h y h' same

theorem chosen (p : Nat) (tests : Signals (Word n)) (u : Unique xs) (k : Nat) :
    Clean xs (orient p tests k xs) := by
  induction k generalizing xs with
  | zero => exact empty _
  | succ k ih =>
    match xs with
    | [] | [_] => exact empty _
    | a::b::rest =>
      have ma : a ∈ a::b::rest := .head _
      have mb : b ∈ a::b::rest := .tail _ (.head _)
      have all : ∀ c ∈ rest, c ∈ a::b::rest := fun _ h => .tail _ (.tail _ h)
      have ab := u.1 b (.head _)
      have na : ∀ c ∈ rest, ¬Same a c := fun _ h => u.1 _ (.tail _ h)
      have s := ih u.2.2
      change Clean _ (choose p tests (orient p tests k rest) a b)
      rcases (choice p tests (orient p tests k rest) a b).1 with eq | eq
      · rw [eq]
        exact s.add ma mb all ab na u.2.1
      · rw [eq]
        exact s.add mb ma all (fun same => ab fun j => (same j).symm) u.2.1 na

def upward (A : Batch (Fin n)) (x : Word n) := Cone.positive A x = true

theorem mono_up (A : Batch (Fin n)) : Increasing (upward A) := by
  intro x y less yes
  obtain ⟨a, ha, sub⟩ := (Cone.positive_iff A x).mp yes
  exact (Cone.positive_iff A y).mpr ⟨a,ha,fun j hj => less j (sub j hj)⟩

theorem up_yes (A : Batch (Fin n)) : Cone.Yes (upward A) A :=
  fun x hx => (Cone.positive_iff A x).mpr ⟨x,hx,fun _ h => h⟩

theorem Clean.up_no (s : Clean xs pairs) (layered : On i xs) :
    Cone.No (upward (lhs pairs)) (rhs pairs) := by
  intro y hy yes
  obtain ⟨x, hx, sub⟩ := (Cone.positive_iff _ _).mp yes
  have h := aligned (layered x (s.fromLeft _ hx)) (layered y (s.fromRight _ hy)) sub
  exact s.disjoint x hx y hy h

end PNP.Pure.Balance

#print axioms PNP.Pure.Balance.chosen
#print axioms PNP.Pure.Balance.mono_up
#print axioms PNP.Pure.Balance.up_yes
#print axioms PNP.Pure.Balance.Clean.up_no
