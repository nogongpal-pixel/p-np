import PNP.PureEquivalence

/-!
# Exact strength of one live marked step

When the error may approach the full sample size, a live directed
comparison only rules out a small monotone test. Even equal lengths
and the local cover constraints are automatic for that converse.
-/

namespace PNP.Pure.Cone

open Tape

variable {I W : Type} {n s e : Nat} {A B : Batch W}

theorem one_hit {x : Input W} {g : Input W → Bool}
    (mem : x ∈ A) (yes : g x = true) : 0 < hits A g := by
  induction mem with
  | @head l =>
    exact Nat.lt_of_lt_of_eq (Nat.zero_lt_succ (hits l g)) (add_eq rfl (congrArg bit yes.symm))
  | tail _ _ ih => exact Nat.lt_of_lt_of_le ih (Nat.le_add_right _ _)

theorem cap (A : Batch W) (g : Input W → Bool) : hits A g ≤ A.length :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (partition A g))

theorem exact_if_big {g : Input W → Bool} (live : 0 < A.length)
    (big : hits B g + A.length.pred < hits A g) :
    (∀ x ∈ A, g x = true) ∧ ∀ x ∈ B, g x = false := by
  have lower : A.length ≤ hits A g :=
    Nat.le_trans (Nat.le_of_eq (Nat.succ_pred_eq_of_pos live).symm)
      (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) big)
  constructor
  · intro x mem
    apply is_true
    intro no
    have pos : 0 < misses A g :=
      one_hit (g := fun z => !(g z)) mem (congrArg Bool.not no)
    exact Nat.not_le_of_lt (Nat.lt_add_of_pos_right pos)
      (Nat.le_trans (Nat.le_of_eq (partition A g)) lower)
  · intro x mem
    apply Bool.eq_false_iff.mpr
    intro yes
    have le : A.length ≤ hits B g + A.length.pred :=
      Nat.le_trans (Nat.le_of_eq ((Nat.succ_pred_eq_of_pos live).symm.trans
        (Nat.add_comm A.length.pred 1))) (Nat.add_le_add_right (one_hit mem yes) _)
    exact Nat.not_le_of_lt big (Nat.le_trans (cap A g) le)

theorem one_copy (u : I → W) {l : List I} {i : I} (h : i ∈ l) :
    u i ∈ Vote.sample (fun _ => 1) u l := by
  induction h with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

variable {f : Word n → Prop} {b : Word n → Bool}

def color (b : Word n → Bool) (v : Bool) :=
  Cycle.pick (fun x => decide (b x = v)) (words n)

theorem color_eq {v : Bool} {x : Word n} (m : x ∈ color b v) : b x = v :=
  (truth _).mp (Cycle.picked m).2

theorem color_exact (mono : Increasing f) (label : ∀ x, f x ↔ b x = true)
    (sep : Vote.Separates s (color b true) (color b false)) : Fits s b := by
  obtain ⟨g, fit, yes, no⟩ := sep
  obtain ⟨t, le, test⟩ := fit
  refine ⟨t, le, test.agree ?_⟩
  intro x
  obtain ⟨y, hy, same⟩ := representatives x
  have mem : y ∈ color b (b x) :=
    Cycle.include_point hy ((truth _).mpr (Cycle.respect mono label same))
  have val : g y = b x := by
    cases h : b x with
    | true => exact yes y (h ▸ mem)
    | false => exact no y (h ▸ mem)
  exact Iff.trans ⟨test.increasing (Cycle.sub_of_same (fun j => (same j).symm)),
    test.increasing (Cycle.sub_of_same same)⟩ (bit_congr val)

def Single (s : Nat) (f : Word n → Prop) :=
  ∃ (P N : Batch (Fin n)), P.length = N.length ∧ Yes f P ∧ No f N ∧
    0 < P.length ∧ Within s P N P.length.pred

theorem single_of_hard (mono : Increasing f) (label : ∀ x, f x ↔ b x = true)
    (hard : ¬Fits s b) : Single s f := by
  let A := color b true
  let B := color b false
  have impossible : ¬Vote.Separates s A B := fun h => hard (color_exact mono label h)
  have someA : ∃ a, a ∈ A := by
    cases eq : A with
    | nil => exact False.elim (impossible (eq.symm ▸ Vote.zero_test s B))
    | cons _ _ => exact ⟨_, .head _⟩
  have someB : ∃ a, a ∈ B := by
    cases eq : B with
    | nil => exact False.elim (impossible (eq.symm ▸ Vote.one_test s A))
    | cons _ _ => exact ⟨_, .head _⟩
  obtain ⟨x, hx⟩ := someA
  obtain ⟨y, hy⟩ := someB
  let l := Vote.pairs A B
  let w : Vote.Pair n → Nat := fun _ => 1
  let P := Vote.sample w Prod.fst l
  let N := Vote.sample w Prod.snd l
  have pos : 0 < P.length :=
    Nat.lt_of_lt_of_eq (Vote.component w
      (show (x,y) ∈ l from cross_has Prod.mk hx hy)) (Vote.sample_size _ _ _).symm
  refine ⟨P, N, (Vote.sample_size _ _ _).trans (Vote.sample_size _ _ _).symm, ?_, ?_, pos, ?_⟩
  · exact Vote.sample_forall w (fun _ h => (label _).mpr (color_eq (Vote.in_pairs h).1))
  · exact Vote.sample_forall w (fun _ h val =>
      Bool.noConfusion (((label _).mp val).symm.trans (color_eq (Vote.in_pairs h).2)))
  · intro g fit
    apply Nat.le_of_not_lt
    intro big
    have exactTest := exact_if_big pos big
    exact impossible ⟨g, fit, fun a ha =>
      exactTest.1 a (one_copy Prod.fst (cross_has Prod.mk ha hy)),
      fun z hz => exactTest.2 z (one_copy Prod.snd (cross_has Prod.mk hx hz))⟩

theorem hard_of_step (label : ∀ x, f x ↔ b x = true) {P N : Batch (Fin n)}
    (pos : Yes f P) (neg : No f N) (step : Within s P N e) (low : e < P.length) :
    ¬Fits s b :=
  fun fit =>
    have a : hits P b = P.length := full P fun x h => (label x).mp (pos x h)
    have c : hits N b = 0 := empty N fun x h hb => neg x h ((label x).mpr hb)
    Nat.not_le_of_lt low (Nat.le_trans (Nat.le_of_eq a.symm) <|
      Nat.le_trans (step b fit) (Nat.le_of_eq ((add_eq c rfl).trans (Nat.zero_add _))))

theorem single_iff (mono : Increasing f) (label : ∀ x, f x ↔ b x = true) :
    Single s f ↔ ¬Fits s b := by
  constructor
  · intro h
    obtain ⟨_, _, _, pos, neg, live, step⟩ := h
    exact hard_of_step label pos neg step (Nat.pred_lt_self live)
  · exact single_of_hard mono label

theorem obstruction_iff (mono : Increasing f) (label : ∀ x, f x ↔ b x = true) :
    Obstruction s f ↔ ¬Fits s b := by
  constructor
  · intro h
    obtain ⟨_, _, _, pos, neg, step, low, _⟩ := h
    exact hard_of_step label pos neg step low
  · intro h
    obtain ⟨P, N, _, pos, neg, live, step⟩ := single_of_hard mono label h
    have low := Nat.pred_lt_self live
    exact ⟨P, N, _, pos, neg, step, low, broad mono step pos neg low⟩

end PNP.Pure.Cone

#print axioms PNP.Pure.Cone.exact_if_big
#print axioms PNP.Pure.Cone.single_iff
#print axioms PNP.Pure.Cone.obstruction_iff
