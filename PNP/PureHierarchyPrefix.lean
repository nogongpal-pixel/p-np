import PNP.PureHierarchyProject

/-!
# One fixed cylinder of errors per deterministic opponent

Every suffix is allowed, even the empty suffix. The horizon can
depend on length. Only the local halting fact at the point of
comparison is needed, separately for each input.
-/

namespace PNP.Pure.Tape.DiagonalTime

open Universal Window

variable {Q Γ : Type} (M : Machine Q Γ) {R L n t : Nat} {x : Word n}

def dual : Machine Q Γ := { M with accept := fun s => !M.accept s }

theorem dual_state (x : Word n) (k : Nat) : (dual M).after x k = M.after x k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg M.step ih

def Code (M : Machine Q Γ) (R : Nat) :=
  headerWord R (Index.describe (dual M))

def Room (M : Machine Q Γ) (R : Nat) :=
  2 ≤ R ∧ M.states.length ≤ R ∧ M.symbols.length ≤ R

def CorrectAt (F : Family) (x : Word n) (t : Nat) :=
  M.halted (M.after x t).state = true ∧ (F n x ↔ M.result x t = true)

theorem delayed (stop : M.halted (M.after x t).state = true) (le : t ≤ L) :
    (dual M).result x L = true ↔ M.result x t ≠ true :=
  have state := (congrArg Config.state (dual_state M x L)).trans (M.stable x stop le)
  (bit_congr (congrArg (fun s => !M.accept s) state)).trans (Window.invert_iff _)

variable {q p : Nat → Nat}

theorem reversal (room : Room M R) (start : Begins (dual M) R x) (long : n+n ≤ L)
    (len : q n = certSize L) (stop : M.halted (M.after x t).state = true) (le : t ≤ L) :
    project q n x ↔ M.result x t ≠ true := by
  have low := Nat.le_trans (Nat.le_succ R) (Nat.le_trans (head_long R) start.1)
  have top := Nat.le_trans low (Nat.le_trans (Nat.le_add_right _ _) long)
  exact (project_iff (dual M) ⟨long,room.1,top,room.2⟩ start len).trans (delayed M stop le)

theorem wrong (room : Room M R) (start : Begins (dual M) R x) (long : n+n ≤ L)
    (len : q n = certSize L) (le : t ≤ L) :
    ¬CorrectAt M (project q) x t := by
  intro ok
  have clash := ok.2.symm.trans (reversal M room start long len ok.1 le)
  have no := fun h => clash.mp h h
  exact no (clash.mpr no)

def horizon (p : Nat → Nat) (n : Nat) := p n + (n+n)

def cost (p : Nat → Nat) (n : Nat) := certSize (horizon p n)

theorem cost_poly (poly : Poly p) : Poly (cost p) :=
  certSize_poly.compose (poly.add (Poly.variableN.add .variableN))

theorem wrong_prefix (room : Room M R) (p : Nat → Nat) (w : Word n) :
    ¬CorrectAt M (project (cost p)) (append (Code M R) w) (p (headSize R+n)) :=
  wrong M room (extend_prefix (dual M) R w) (Nat.le_add_left _ _) rfl
    (Nat.le_add_right _ _)

def Everywhere (F : Family) (p : Nat → Nat) :=
  ∀ (S Δ : Type) (A : Machine S Δ), ∃ a, ∃ u : Word a,
    ∀ k, ∀ w : Word k, ∀ t, t ≤ p (a+k) → ¬ CorrectAt A F (append u w) t

theorem wide (p : Nat → Nat) : Everywhere (project (cost p)) p := by
  intro S Δ A
  let R := 2 + (A.states.length + A.symbols.length)
  have room : Room A R := ⟨Nat.le_add_right _ _,
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _),
    Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)⟩
  exact ⟨_,Code A R,fun _ w _ le =>
    wrong A room (extend_prefix (dual A) R w) (Nat.le_add_left _ _) rfl
      (Nat.le_trans le (Nat.le_add_right _ _))⟩

theorem all_clocks : ∃ V, InP V ∧
    ∀ p, Poly p → ∃ q, Poly q ∧ ∃ F, InNP F ∧ Everywhere F p ∧
      ∀ n (x : Word n), F n x ↔ ∃ y : Word (q n), V (n+q n) (append x y) :=
  ⟨check,check_in_p,fun p poly =>
    ⟨cost p,cost_poly poly,project (cost p),in_np (cost_poly poly),wide p,fun _ _ => Iff.rfl⟩⟩

end PNP.Pure.Tape.DiagonalTime

#print axioms PNP.Pure.Tape.DiagonalTime.dual_state
#print axioms PNP.Pure.Tape.DiagonalTime.delayed
#print axioms PNP.Pure.Tape.DiagonalTime.reversal
#print axioms PNP.Pure.Tape.DiagonalTime.wrong
#print axioms PNP.Pure.Tape.DiagonalTime.cost_poly
#print axioms PNP.Pure.Tape.DiagonalTime.wrong_prefix
#print axioms PNP.Pure.Tape.DiagonalTime.wide
#print axioms PNP.Pure.Tape.DiagonalTime.all_clocks
