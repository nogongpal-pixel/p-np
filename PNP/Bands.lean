import PNP.Path

/-!
# Hard intervals forced by a directed walk

The measured quantity can be any bounded natural-valued statistic whose
upper thresholds have small monotone circuits. No circuit computing the
target predicate is assumed. Lists and loss counts have the meaning in Path.
-/

namespace PNP.Bands

open Path

variable {W : Type} {A B : Batch W} {k s n loss : Nat}

theorem hits_imp {g h : Val W → Prop} (A : Batch W)
    (imp : ∀ v ∈ A, g v → h v) : hits A g ≤ hits A h := by
  induction A with
  | nil => exact Nat.le_refl _
  | cons v vs ih =>
    have step := ih fun u hu => imp u (List.mem_cons_of_mem _ hu)
    have top := imp v (List.mem_cons_self ..)
    simp only [hits, List.filter_cons] at step ⊢
    grind

theorem boundary {P : Nat → Prop} {a n : Nat} (ha : P a) (bound : ∀ j, P j → j ≤ n) :
    ∃ b, a ≤ b ∧ P b ∧ ¬P (b + 1) := by
  apply Classical.byContradiction
  intro no
  have all : ∀ t, a ≤ t → P t := by
    intro t ht
    induction ht with
    | refl => exact ha
    | @step t h ih => exact Classical.byContradiction fun he => no ⟨t, h, ih, he⟩
  have top := bound (n + 1) (all _ (Nat.le_succ_of_le (bound a ha)))
  exact Nat.not_succ_le_self _ top

structure Stat (W : Type) (s n : Nat) where
  value : Val W → Nat
  bound : ∀ v, value v ≤ n
  cuts : ∀ a, ∃ c, c ≤ s ∧ Mono c (fun v => a ≤ value v)

variable {f : Val W → Prop} (w : Stat W s n)

def Hard (f : Val W → Prop) (a b : Nat) :=
  ∀ {c : Nat} {M : Val W → Prop}, c ≤ s → Mono c M →
    (∀ v, f v → a ≤ w.value v → M v) →
    (∀ v, ¬f v → M v → b < w.value v) → False

/-- The next interval starts at the previous right endpoint. -/
inductive Packed (f : Val W → Prop) : Nat → Nat → Prop where
  | empty : Packed f 0 0
  | add {k a b : Nat} : Packed f k a → a ≤ b → Hard w f a b → Packed f (k+1) b

inductive Trace (s : Nat) (f : Val W → Prop) (A : Batch W) : Batch W → Nat → Nat → Prop where
  | start : Trace s f A A 0 0
  | move {B C : Batch W} {k loss e : Nat} :
      Trace s f A B k loss → Within s B C e → Trace s f A C k (loss + e)
  | drop {B C : Batch W} {k loss e : Nat} :
      Trace s f A B k loss → Within s B C e →
      (∀ x ∈ B, f x) → (∀ x ∈ C, ¬f x) →
      Trace s f A C (k + 1) (loss + e)

noncomputable def mass (t : Nat) (A : Batch W) := hits A (fun v => t ≤ w.value v)

theorem compare {e : Nat} (t : Nat) (step : Within s A B e) :
    mass w t A ≤ mass w t B + e :=
  (w.cuts t).elim fun _ h => step h.1 h.2

theorem cap (B : Batch W) (t : Nat) (live : 0 < mass w t B) : t ≤ n := by
  obtain ⟨x, _, hx⟩ := List.length_filter_pos_iff.mp live
  exact Nat.le_trans (@of_decide_eq_true _ (Classical.propDecidable _) hx) (w.bound x)

theorem hard_at {a b e : Nat} (step : Within s A B e)
    (yes : ∀ x ∈ A, f x) (no : ∀ x ∈ B, ¬f x)
    (gap : mass w (b+1) B + e < mass w a A) : Hard w f a b := by
  intro c M cost circuit up down
  have left : mass w a A ≤ hits A M :=
    hits_imp A fun v hv => up v (yes v hv)
  have right : hits B M ≤ mass w (b+1) B :=
    hits_imp B fun v hv => down v (no v hv)
  have mid := step cost circuit
  omega

/-- Each credited drop supplies a hard interval. The chain starts at 0. -/
theorem extract (h : Trace s f A B k loss) (small : loss < A.length) :
    ∃ t, Packed w f k t ∧ A.length ≤ mass w t B + loss := by
  induction h with
  | start =>
    refine ⟨0, .empty, ?_⟩
    simp [mass, hits]
    simp only [(List.filter_eq_self (l := A) (p := fun _ => true)).mpr (fun _ _ => rfl),
      Nat.le_refl]
  | @move B C k loss e _ step ih =>
    obtain ⟨t, chain, live⟩ := ih (by omega)
    exact ⟨t, chain, pay live (compare w t step)⟩
  | @drop B C k loss e _ step yes no ih =>
    obtain ⟨a, chain, live⟩ := ih (by omega)
    have init := pay live (compare w a step)
    obtain ⟨b, hab, good, bad⟩ := boundary
      (P := fun t => A.length ≤ mass w t C + (loss + e)) (n := n)
      init (fun j hj => cap w C j (by omega))
    exact ⟨b, .add chain hab (hard_at w step yes no (by omega)), good⟩

theorem total {d t : Nat} (minWidth : ∀ a b, a ≤ b → b ≤ n → Hard w f a b → a+d ≤ b)
    (p : Packed w f k t) (bounded : t ≤ n) : k*d ≤ t := by
  induction p with
  | empty => simp
  | @add k a b _ ab bad ih =>
    have prev := ih (Nat.le_trans ab bounded)
    have last := minWidth a b ab bounded bad
    rw [Nat.succ_mul]
    exact Nat.le_trans (Nat.add_le_add_right prev d) last

theorem capacity {d : Nat} (minWidth : ∀ a b, a ≤ b → b ≤ n → Hard w f a b → a+d ≤ b)
    (h : Trace s f A B k loss) (small : loss < A.length) : k*d ≤ n := by
  obtain ⟨t, chain, live⟩ := extract w h small
  have ht := cap w B t (by omega)
  exact Nat.le_trans (total w minWidth chain ht) ht

#print axioms extract
#print axioms capacity

end PNP.Bands
