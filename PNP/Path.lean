import PNP.Transcript

/-!
# A bound along a sequence of tests

A sample is a finite list with repetitions. Loss is an integer number of
samples. A zero-cost rising step and an expensive comparison are both covered.
A credited drop uses the actual output on every point of the two samples.
-/

namespace PNP
namespace Path

variable {W : Type}

abbrev Batch (W : Type) := List (Val W)

open Classical in
noncomputable def hits (A : Batch W) (g : Val W → Prop) : Nat :=
  (A.filter (fun v => decide (g v))).length

def Within (s : Nat) (A B : Batch W) (e : Nat) : Prop :=
  ∀ {a : Nat} {g : Val W → Prop}, a ≤ s → Mono a g → hits A g ≤ hits B g + e

inductive Walk (p : Program W) (A : Batch W) : Batch W → Nat → Nat → Prop where
  | start : Walk p A A 0 0
  | move {B C : Batch W} {k loss e : Nat} :
      Walk p A B k loss → Within p.size B C e → Walk p A C k (loss + e)
  | drop {B C : Batch W} {k loss e : Nat} :
      Walk p A B k loss → Within p.size B C e →
      (∀ x ∈ B, p.eval x) → (∀ x ∈ C, ¬p.eval x) →
      Walk p A C (k + 1) (loss + e)

variable {p : Program W} {A B : Batch W} {k loss : Nat}

def high (p : Program W) (k : Nat) (v : Val W) := 2 * k ≤ p.code v

theorem hits_eq {g h : Val W → Prop} (A : Batch W)
    (same : ∀ x ∈ A, g x ↔ h x) : hits A g = hits A h :=
  congrArg List.length (List.filter_congr fun x hx =>
    decide_eq_decide.mpr (same x hx))

theorem onYes (p : Program W) (k : Nat) (v : Val W) (hv : p.eval v) :
    high p k v ↔ 2 * k < p.code v :=
  have odd := (p.output_parity v).mpr hv
  show 2 * k ≤ p.code v ↔ 2 * k < p.code v from by omega

theorem onNo (p : Program W) (k : Nat) (v : Val W) (hv : ¬p.eval v) :
    (2 * k < p.code v) ↔ high p (k + 1) v :=
  have even := mt (p.output_parity v).mp hv
  show (2 * k < p.code v) ↔ 2 * (k + 1) ≤ p.code v from by omega

theorem pay {e z x y : Nat} (first : z ≤ x + loss) (next : x ≤ y + e) :
    z ≤ y + (loss + e) := by omega

theorem high_cost (p : Program W) (k : Nat) :
    ∃ a, a ≤ p.size ∧ Mono a (high p k) :=
  match k with
  | 0 => ⟨0, Nat.zero_le _, (Mono.lit true).agree fun _ =>
      ⟨fun _ => Nat.zero_le _, fun _ => rfl⟩⟩
  | k + 1 => ⟨p.size, Nat.le_refl _, (p.cut (2 * k + 1)).agree fun x =>
      show 2 * k + 1 < p.code x ↔ 2 * (k + 1) ≤ p.code x from by omega⟩

theorem reach (h : Walk p A B k loss) :
    A.length ≤ hits B (high p k) + loss := by
  induction h with
  | start =>
    simp [hits, high]
    simp only [(List.filter_eq_self (l := A) (p := fun _ => true)).mpr (fun _ _ => rfl),
      Nat.le_refl]
  | @move _ _ k _ _ _ step ih =>
    exact (high_cost p k).elim fun _ hcost => pay ih (step hcost.1 hcost.2)
  | @drop B C k loss e _ step yes no ih =>
    have comparison := step (Nat.le_refl _) (p.cut (2 * k))
    rw [← hits_eq B (fun x hx => onYes p k x (yes x hx)),
        hits_eq C (fun x hx => onNo p k x (no x hx))] at comparison
    exact pay ih comparison

open Classical in
theorem impossible (h : 2 ^ p.negs ≤ k) (B : Batch W) :
    hits B (high p k) = 0 :=
  have never : ∀ v, ¬high p k v := fun v =>
    have limit := p.code_bound v
    show ¬2 * k ≤ p.code v from by omega
  congrArg List.length (List.filter_eq_nil_iff.mpr fun v _ he =>
    never v (of_decide_eq_true he))

/-- In a walk with less than one full batch of directed error,
    k credited output drops require strictly more than k transcripts. -/
theorem lower_bound (h : Walk p A B k loss) (small : loss < A.length) :
    k < 2 ^ p.negs :=
  Nat.lt_of_not_ge fun tooMany =>
    have bound := reach h
    have none := impossible tooMany B
    by omega

#print axioms lower_bound

end Path
end PNP
