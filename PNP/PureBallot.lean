import PNP.PureGame
import PNP.PureCones

/-!
# From strict rankings of opposite-label pairs to one threshold test
-/

namespace PNP.Pure.Vote

open Tape

variable {X : Type} {n p s t : Nat} {A B : Batch (Fin n)}

def Separates (s : Nat) (A B : Batch (Fin n)) :=
  ∃ g, Fits s g ∧ (∀ x ∈ A, g x = true) ∧ (∀ y ∈ B, g y = false)

theorem peak (r : X → Nat) (l : List X) :
    l = [] ∨ ∃ y ∈ l, ∀ z ∈ l, r z ≤ r y := by
  induction l with
  | nil => exact .inl rfl
  | cons a l ih =>
    right
    rcases ih with nil | tail
    · subst l
      refine ⟨a, .head _, ?_⟩
      intro z mem
      cases mem with
      | head => exact Nat.le_refl _
      | tail _ bad => exact nomatch bad
    obtain ⟨b, mb, best⟩ := tail
    rcases Nat.lt_or_ge (r a) (r b) with less | ge
    · exact ⟨b, .tail _ mb,
        (Cone.every (P := fun z => r z ≤ r b)).mp ⟨best, Nat.le_of_lt less⟩⟩
    · exact ⟨a, .head _,
        (Cone.every (P := fun z => r z ≤ r a)).mp
          ⟨fun z h => Nat.le_trans (best z h) ge, Nat.le_refl _⟩⟩

theorem zero_test (s : Nat) (B : Batch (Fin n)) : Separates s [] B :=
  ⟨fun _ => false, ⟨0, Nat.zero_le _, .lit false⟩,
    fun _ h => (nomatch h), fun _ _ => rfl⟩

theorem one_test (s : Nat) (A : Batch (Fin n)) : Separates s A [] :=
  ⟨fun _ => true, ⟨0, Nat.zero_le _, .lit true⟩,
    fun _ _ => rfl, fun _ h => nomatch h⟩

theorem combine_votes (V : Ballot n) (len : V.length = t) (cost : ∀ g ∈ V, Fits s g)
    (ranked : ∀ x ∈ A, ∀ y ∈ B, votes V y < votes V x) :
    Separates (countCost t s) A B := by
  rcases peak (votes V) B with empty | some
  · subst B
    exact one_test _ _
  obtain ⟨y, my, top⟩ := some
  let q := votes V y + 1
  let g := threshold V (fun h => h) q
  have test : Fits (countCost V.length s) g :=
    (Real.threshold (e := fun x => x) V (fun h => h)
      (fun h mem => (cost h mem).real) q).fits
  have cap := Nat.le_of_eq (congrArg (fun t => countCost t s) len)
  exact ⟨g, test.weaken cap, fun x hx => counted.mpr (ranked x hx y my), fun z hz =>
    Bool.eq_false_iff.mpr (fun h => Nat.not_le_of_lt (Nat.lt_succ_of_le (top z hz))
      (counted.mp h))⟩

abbrev Pair (n : Nat) := Word n × Word n

def pairs (A B : Batch (Fin n)) : List (Pair n) := cross Prod.mk B A

theorem in_pairs {q : Pair n} (h : q ∈ pairs A B) : q.1 ∈ A ∧ q.2 ∈ B := by
  induction A with
  | nil => exact nomatch h
  | cons a l ih =>
    rcases Catalogue.split_mem h with now | later
    · obtain ⟨y, my, eq⟩ := map_back _ _ now
      subst q
      exact ⟨.head _, my⟩
    · have mem := ih later
      exact ⟨.tail _ mem.1, mem.2⟩

def Close (s p : Nat) (A B : Batch (Fin n)) :=
  ∃ (Y Z : Batch (Fin n)) (e : Nat),
    (∀ x ∈ Y, x ∈ A) ∧ (∀ x ∈ Z, x ∈ B) ∧ Y.length = Z.length ∧
    Within s Y Z e ∧ (p+1)*e < Y.length

theorem pair_choice (hp : 0 < p) (s : Nat)
    (sizeA : A.length ≤ 2^n) (sizeB : B.length ≤ 2^n) :
    Separates (countCost (rounds p n) s) A B ∨ Close s p A B := by
  cases A with
  | nil => exact .inl (zero_test _ _)
  | cons a as =>
    cases B with
    | nil => exact .inl (one_test _ _)
    | cons b bs =>
      let l := pairs (a :: as) (b :: bs)
      have alive : ∃ i, i ∈ l := ⟨(a,b), cross_has Prod.mk (.head _) (.head _)⟩
      have bound : l.length ≤ 2^(n+n) :=
        Nat.le_trans (Nat.le_of_eq (cross_size _ _ _)) <|
          Nat.le_trans (Nat.mul_le_mul sizeA sizeB) (Nat.le_of_eq (powers _ _ _))
      rcases game hp s Prod.fst Prod.snd alive bound with close | rank
      · obtain ⟨w, e, err, step⟩ := close
        exact .inr ⟨sample w Prod.fst l, sample w Prod.snd l, e,
          sample_forall w (fun _ h => (in_pairs h).1),
          sample_forall w (fun _ h => (in_pairs h).2),
          (sample_size _ _ _).trans (sample_size _ _ _).symm, step,
          Nat.lt_of_lt_of_eq err (sample_size _ _ _).symm⟩
      · obtain ⟨V, len, fit, good⟩ := rank
        exact .inl (combine_votes V len fit
          (fun x hx y hy => good (x,y) (cross_has Prod.mk hx hy)))

end PNP.Pure.Vote

#print axioms PNP.Pure.Vote.combine_votes
#print axioms PNP.Pure.Vote.pair_choice
