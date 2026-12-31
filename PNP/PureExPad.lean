import PNP.PureExPadProcess

/-!
# Removing an exponential suffix in the single-tape model

For each fixed positive d, the machine reads a plain input, prepares
exactly 2^(n/d) copies of the fill symbol, returns to the origin and
then implements each simulated step in a single step. The preparation
bound is independent of d, of the simulated machine and of its clock.
-/

namespace PNP.Pure.Tape.Pad.ExPad

open PNP.Pure.Tape.Pad.Prefix

variable {Q Γ : Type} {d n : Nat} (hd : 0 < d) (M : Machine Q Γ) (fill : Γ)
variable {t : Nat → Nat} {F : Family}

theorem ready (x : Word n) :
    ∃ k, k ≤ budget (n+2^(n/d)) ∧
      Shadow Mode.run Symbol.value
        (march (wrapper M (padded M fill) hd) ((wrapper M (padded M fill) hd).load x) k)
        (start M fill x (2^(n/d))) := by
  obtain ⟨k,le,hit⟩ := built M (padded M fill) hd x
  exact ⟨k,le,hit.1,hit.2.1,fun j => (hit.2.2 j).trans (padded_cell M fill x _ j)⟩

theorem simulate_at (x : Word n) {s u : Nat} {P : Prop}
    (room : budget (n+2^(n/d)) ≤ u)
    (good : Outcome M (march M (start M fill x (2^(n/d))) s) P) :
    Outcome (wrapper M (padded M fill) hd)
      ((wrapper M (padded M fill) hd).after x (u+s)) P := by
  obtain ⟨k,le,hit⟩ := ready hd M fill x
  rw [← march_load]
  exact Prefix.simulate (rules M (padded M fill) hd) (fun _ => rfl) (fun _ => rfl)
    hit (Nat.le_trans le room) good

theorem decides (ok : Works M fill (fun n => 2^(n/d)) t F) :
    (wrapper M (padded M fill) hd).Decides (fun n => budget (n+2^(n/d)) + t n) F :=
  fun n x => simulate_at hd M fill x (s := t n) (P := F n x) (Nat.le_refl _) (ok n x)

theorem quadratic_decides (ok : Works M fill (fun n => 2^(n/d)) t F) :
    (wrapper M (padded M fill) hd).Decides (fun n => 7*(n+2^(n/d)+1)^2 + t n) F :=
  fun n x => simulate_at hd M fill x (s := t n) (P := F n x) (quadratic _) (ok n x)

theorem uniform :
    ∃ B : Nat → Nat, Poly B ∧ ∀ d : Nat, 0 < d →
      let p : Nat → Nat := fun n => 2^(n/d)
      ∀ {Q Γ : Type} (M : Machine Q Γ) (fill : Γ) {t : Nat → Nat} {F : Family},
        Works M fill p t F →
          ∃ (U V : Type) (A : Machine U V), A.Decides (fun n => B (n+p n) + t n) F :=
  ⟨budget,budget_poly,fun _ pos {_ _} N z {_ _} ok => ⟨_,_,_,decides pos N z ok⟩⟩

end PNP.Pure.Tape.Pad.ExPad

#print axioms PNP.Pure.Tape.Pad.ExPad.ready
#print axioms PNP.Pure.Tape.Pad.ExPad.simulate_at
#print axioms PNP.Pure.Tape.Pad.ExPad.decides
#print axioms PNP.Pure.Tape.Pad.ExPad.quadratic_decides
#print axioms PNP.Pure.Tape.Pad.ExPad.uniform
