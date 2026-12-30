import PNP.PureLayerChoice

/-!
# Assemble a general circuit when all weight layers are easy

Use the common label restricted by each exact weight indicator as the
signal specification. No global selection of layer implementations is needed.
-/

namespace PNP.Pure.Cycle

open Tape

variable {n s i k : Nat} {f : Word n → Prop} {b : Word n → Bool}

def exactWeight (i : Nat) (x : Word n) :=
  atLeast i (wt x) && !(atLeast (i+1) (wt x))

theorem exact_iff (x : Word n) (i : Nat) : exactWeight i x = true ↔ wt x = i := by
  constructor
  · intro h
    obtain ⟨lower, stop⟩ := (and_bit _ _).mpr h
    have upper := Nat.le_of_not_lt (a := i) (b := wt x) fun bad =>
      have hit : atLeast (i+1) (wt x) = true := counted.mpr bad
      Bool.noConfusion ((congrArg Bool.not hit).symm.trans stop)
    exact Nat.le_antisymm upper (counted.mp lower)
  · intro h
    have notHigh : atLeast (i+1) (wt x) = false :=
      Bool.eq_false_iff.mpr fun high =>
        Nat.not_succ_le_self i (Nat.le_trans (counted.mp high) (Nat.le_of_eq h))
    exact (and_bit _ _).mp ⟨counted.mpr (Nat.le_of_eq h.symm), congrArg Bool.not notHigh⟩

def selectCost (n : Nat) := cutCost n + (cutCost n + 1) + 1

def sliceCost (n s : Nat) := selectCost n + s + 1

def joinCost (n s : Nat) := (sliceCost n s + 1)*(n+1)

theorem test_cut (n i : Nat) : Run (raw n) (fun x => atLeast i (wt x)) (cutCost n) :=
  (Run.real (weight_cut (positions n) i).real).weaken
    (Nat.le_of_eq (congrArg cutCost (positions_length n)))

theorem selector (n i : Nat) : Run (raw n) (exactWeight i) (selectCost n) :=
  Run.gate .both (test_cut n i) (test_cut n (i+1)).negate

def slice (b : Word n → Bool) (i : Nat) (x : Word n) := exactWeight i x && b x

theorem one_layer (label : ∀ x, f x ↔ b x = true) (easy : EasyLayer i s f) :
    Run (raw n) (slice b i) (sliceCost n s) := by
  obtain ⟨g, fit, corr⟩ := easy
  apply (Run.gate .both (selector n i) (Run.real fit.real)).agree
  intro x
  change (exactWeight i x && g x) = (exactWeight i x && b x)
  cases h : exactWeight i x with
  | false => rfl
  | true =>
    exact bool_agree (((corr x ((exact_iff _ _).mp h)).symm).trans (label x))

theorem joined (label : ∀ x, f x ↔ b x = true)
    (layers : ∀ i ∈ window n, EasyLayer i s f) : Run (raw n) b (joinCost n s) := by
  have run := Run.any (window n) (slice b) (fun i h => one_layer label (layers i h))
  have size := Nat.le_of_eq (congrArg (fun m => (sliceCost n s + 1)*m) (window_length n))
  apply (run.weaken size).agree
  intro x
  have cap : wt x ≤ n :=
    Nat.le_trans (count_cap _ _) (Nat.le_of_eq (positions_length n))
  exact bool_agree <| (any_iff _ _).trans
    ⟨fun h => h.elim fun _ p => ((and_bit _ _).mpr p.2).2,
     fun h => ⟨wt x, window_mem cap, (and_bit _ _).mp ⟨(exact_iff _ _).mpr rfl, h⟩⟩⟩

def budget (n s k : Nat) := joinCost n (easyCost n s k)

theorem combine (mono : Increasing f) (labels : Labelled f) (s : Nat) (hk : 0 < k) :
    (∃ p : Program (Fin n), p.size ≤ budget n s k ∧ Solves p f) ∨ PairAt s k f := by
  have classify : ∀ l : List Nat,
      (∀ i ∈ l, EasyLayer i (easyCost n s k) f) ∨ PairAt s k f := by
    intro l
    induction l with
    | nil => exact .inl fun _ h => nomatch h
    | cons i l ih =>
      exact ih.elim (fun tail =>
        (dichotomy mono labels hk s i).elim (fun first =>
          .inl ((Cone.every (P := fun j => EasyLayer j (easyCost n s k) f)).mp
            ⟨tail, first⟩)) Or.inr) Or.inr
  rcases classify (window n) with small | cycle
  · obtain ⟨b, label⟩ := labels
    obtain ⟨p, cost, eq⟩ := joined label small
    exact .inl ⟨p, cost, fun x => (label x).trans (bit_congr (eq x).symm)⟩
  · exact .inr cycle

theorem poly_budget {S K : Nat → Nat} (test : Poly S) (turns : Poly K) :
    Poly (fun n => budget n (S n) (K n)) :=
  have one := Poly.constant 1
  have two := Poly.constant 2
  have size := Poly.variableN
  have p := turns.add turns
  have a := p.mul (p.add two)
  have half := a.mul ((size.add size).add one)
  have time := half.add half
  have weight := (two.mul (time.add one)).mul time
  have cost := weight.add ((poly_extra test).mul time)
  have select := (poly_cut.add (poly_cut.add one)).add one
  have piece := (select.add cost).add one
  (piece.add one).mul (size.add one)

end PNP.Pure.Cycle

#print axioms PNP.Pure.Cycle.exact_iff
#print axioms PNP.Pure.Cycle.one_layer
#print axioms PNP.Pure.Cycle.joined
#print axioms PNP.Pure.Cycle.combine
#print axioms PNP.Pure.Cycle.poly_budget
