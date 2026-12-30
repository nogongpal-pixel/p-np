import PNP.PureWeights
import PNP.PureSparse

/-!
# Finite dichotomy for directed comparisons

At every round either one budgeted monotone test separates the two
samples by the requested gap, or the samples already certify a small
directed error against every test. No maximum over functions is assumed.
-/

namespace PNP.Pure.Vote

open Tape

variable {n p s m t : Nat} {I : Type} {B C : Batch (Fin n)}

theorem fits_error {r W e a b : Nat} (large : W ≤ r*(e+1))
    (gap : r*a < W+r*b) : a ≤ b+e :=
  Nat.le_of_not_lt fun high =>
    Nat.not_le_of_lt gap <| Nat.le_trans (Nat.add_le_add_right large _) <|
      Nat.le_trans (Nat.le_of_eq ((Nat.add_comm _ _).trans (Nat.mul_add _ _ _).symm))
        (Nat.mul_le_mul_left _ high)

theorem error_level (p W : Nat) (live : 0 < W) :
    ∃ e, (p+1)*e < W ∧ W ≤ (p+1)*(e+1) :=
  have bound : ∀ t, (p+1)*t < W → t ≤ W :=
    fun t h => Nat.le_trans (Nat.le_add_left t (p*t))
      (Nat.le_trans (Nat.le_of_eq (Nat.succ_mul p t).symm) (Nat.le_of_lt h))
  (boundary (P := fun t => (p+1)*t < W) (fun _ => inferInstance)
    (a := 0) live bound).elim fun e he => ⟨e, he.2.1, Nat.le_of_not_lt he.2.2⟩

theorem hits_eq {g f : Word n → Bool} (h : ∀ x, g x = f x) (A : Batch (Fin n)) :
    hits A g = hits A f := by
  induction A with
  | nil => rfl
  | cons x _ ih => exact add_eq ih (congrArg bit (h x))

theorem either_step (p s : Nat) (live : 0 < B.length) (C : Batch (Fin n)) :
    (∃ e, (p+1)*e < B.length ∧ Within s B C e) ∨
    ∃ g, Fits s g ∧ Edge p B C g := by
  have decision := inspect (Edge p B C)
    (fun _ => by unfold Edge; exact inferInstance) (Catalogue.tests n s)
  rcases decision with edge | stalled
  · exact .inr (edge.elim fun g h => ⟨g, Catalogue.sound h.1, h.2⟩)
  · obtain ⟨e, small, large⟩ := error_level p _ live
    refine .inl ⟨e, small, ?_⟩
    intro g fit
    obtain ⟨h, mem, eq⟩ := Catalogue.complete fit
    have bound := fits_error large (Nat.lt_of_not_ge (stalled h mem))
    exact Nat.le_trans (Nat.le_of_eq (hits_eq eq B).symm) <|
      Nat.le_trans bound (Nat.add_le_add_right (Nat.le_of_eq (hits_eq eq C)) e)

abbrev Ballot (n : Nat) := List (Word n → Bool)

def votes (V : Ballot n) (x : Word n) := count (fun g => g x) V

def Stalled (p s : Nat) (l : List I) (x y : I → Word n) :=
  ∃ (w : I → Nat) (e : Nat), (p+1)*e < mass w l ∧ Within s (sample w x l) (sample w y l) e

def Progress (p s t : Nat) (l : List I) (x y : I → Word n) :=
  ∃ (V : Ballot n) (w : I → Nat),
    V.length = t ∧ (∀ g ∈ V, Fits s g) ∧ (∀ i, 0 < w i) ∧
    (p+1)^t * mass w l ≤ (factor p)^t * l.length ∧
    ∀ i, Balanced p t (w i) (votes V (x i)) (votes V (y i))

theorem initial (p s : Nat) (l : List I) (x y : I → Word n) : Progress p s 0 l x y :=
  ⟨[], fun _ => 1, rfl, fun _ h => (nomatch h), fun _ => Nat.zero_lt_succ _,
   Nat.le_of_eq (times rfl (unit _)), fun _ => Nat.le_refl _⟩

theorem play {l : List I} (hp : 0 < p) (alive : ∃ i, i ∈ l)
    (s t : Nat) (x y : I → Word n) : Stalled p s l x y ∨ Progress p s t l x y := by
  induction t with
  | zero => exact .inr (initial p s l x y)
  | succ t ih =>
    rcases ih with endEarly | progress
    · exact .inl endEarly
    obtain ⟨V, w, len, fit, pos, decay, inv⟩ := progress
    have live : 0 < (sample w x l).length :=
      alive.elim fun i hi =>
        Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_le (pos i) (component w hi)) (sample_size _ _ _).symm
    rcases either_step p s live (sample w y l) with stop | go
    · obtain ⟨e, lt, step⟩ := stop
      exact .inl ⟨w, e, Nat.lt_of_lt_of_eq lt (sample_size w x _), step⟩
    obtain ⟨g, cost, edge⟩ := go
    refine .inr ⟨g :: V, adjust p w x y g, congrArg Nat.succ len, ?_, adjust_pos hp pos _ _ _,
      next_bound decay (decrease edge), fun i => update (inv i) (g (x i)) (g (y i))⟩
    intro f mem
    cases mem with
    | head => exact cost
    | tail _ prev => exact fit _ prev

theorem game {l : List I} (hp : 0 < p) (s : Nat) (x y : I → Word n)
    (alive : ∃ i, i ∈ l) (bound : l.length ≤ 2^(n+n)) :
    Stalled p s l x y ∨
      ∃ V : Ballot n, V.length = rounds p n ∧ (∀ g ∈ V, Fits s g) ∧
        ∀ i ∈ l, votes V (y i) < votes V (x i) := by
  rcases play hp alive s (rounds p n) x y with stop | go
  · exact .inl stop
  obtain ⟨V, w, len, fits, _, decay, inv⟩ := go
  have small := squeeze hp bound decay
  exact .inr ⟨V, len, fits, fun i hi =>
    margin hp (inv i) (Nat.lt_of_le_of_lt (component w hi) small)⟩

end PNP.Pure.Vote

#print axioms PNP.Pure.Vote.either_step
#print axioms PNP.Pure.Vote.play
#print axioms PNP.Pure.Vote.game
