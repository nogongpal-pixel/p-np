import PNP.PureLimitFixed
import PNP.PureLimitWidth
import PNP.PureCrossResistant

/-!
# Subquadratic resistance attained inside P

One increasing family in P has both comparison matrices. A common
budget works for the deterministic decider and for a length-n verifier
whose answer is independent of every certificate bit. For zero width,
the same budget also refutes an upgrade from subquadratic opponents
to every polynomial opponent.
-/

namespace PNP.Pure.Tape.Limit

open Triangle Window Bounds

variable {F V : Family} {r s : Frame}

/-- A single machine works at every length under one frame. -/
def DeciderAt (r : Frame) (F : Family) :=
  ∃ (Q Γ : Type) (M : Machine Q Γ), Window.Within M r ∧ M.Decides r.time F

theorem decider (h : InP F) : ∃ r, DeciderAt r F := by
  obtain ⟨Q,Γ,M,T,poly,ok⟩ := h
  exact ⟨⟨M.states.length + M.symbols.length,T,poly⟩,Q,Γ,M,
    ⟨Nat.le_add_right _ _,Nat.le_add_left _ _⟩,ok⟩

theorem DeciderAt.raise (h : DeciderAt r F) (le : Below r s) : DeciderAt s F := by
  obtain ⟨Q,Γ,M,size,ok⟩ := h
  exact ⟨Q,Γ,M,⟨Nat.le_trans size.1 le.1,Nat.le_trans size.2 le.1⟩,
    fun n x =>
      have eq := M.stable x (ok n x).1 (le.2 n)
      ⟨(congrArg M.halted eq).trans (ok n x).1,
        (ok n x).2.trans (bit_congr (congrArg M.accept eq.symm))⟩⟩

theorem DeciderAt.direct (h : DeciderAt r F) (b : Nat) : DFit r b F := by
  obtain ⟨Q,Γ,M,size,ok⟩ := h
  exact ⟨Q,Γ,M,size,fun n _ x => (ok n x).1,fun n _ x => (ok n x).2⟩

theorem DeciderAt.verify (h : DeciderAt r V)
    (same : ∀ n (x y : Word n), V (n+n) (append x y) ↔ F n x) (b : Nat) :
    NFit r (fun n => n) b F := by
  obtain ⟨Q,Γ,M,size,ok⟩ := h
  refine ⟨Q,Γ,M,size,fun n _ x => (ok n x).1,?_⟩
  intro n _ x
  have each := fun y => (same n x y).symm.trans (ok (n+n) (append x y)).2
  exact ⟨fun yes => ⟨constant false n,(each _).mp yes⟩,
    fun h => h.elim fun y hy => (each y).mpr hy⟩

theorem common_budget (h : InP F) :
    ∃ e V, DeciderAt (budget e) F ∧ DeciderAt (budget e) V ∧
      ∀ n (x y : Word n), V (n+n) (append x y) ↔ F n x := by
  obtain ⟨V,known,ignores⟩ := ignores_all h
  obtain ⟨r,d⟩ := decider h
  obtain ⟨s,v⟩ := decider known
  obtain ⟨e,le⟩ := Window.covered (Window.join r s)
  exact ⟨e,V,(d.raise (inc_left r s)).raise le,(v.raise (inc_right r s)).raise le,ignores⟩

theorem zero_dominated (r : Frame) : Dominates r (fun _ => 0) r :=
  fun _ _ => zero_iff.mp

theorem zero_passes (r : Frame) :
    ∀ b, failsAt r (fun _ => 0) r b = false :=
  (dominates_iff _ _ _).mp (zero_dominated r)

theorem ordinary (b : Bool) :
    ∃ F, InP F ∧ (∀ n, Increasing (F n)) ∧ HasMatrix F := by
  obtain ⟨_,_,M,T,poly,ok⟩ := Alternating.linear
  exact ⟨fixed M T b,fixed_in_p M poly ok b,fixed_increasing M poly ok b,
    fixed_matrix M poly ok b⟩

/-- The decider and the verifier are fixed before both the window
and the subquadratic opponent. Every certificate gives the same answer. -/
theorem simultaneous :
    ∃ F e V, InP F ∧ (∀ n, Increasing (F n)) ∧ HasMatrix F ∧
      DeciderAt (budget e) F ∧ DeciderAt (budget e) V ∧
      (∀ n (x y : Word n), V (n+n) (append x y) ↔ F n x) ∧
      (∀ b, NFit (budget e) (fun _ => 0) b F) ∧
      (∀ b, NFit (budget e) (fun n => n) b F) ∧ Resistant F ∧
      PartialGap (budget e) (fun _ => 0) ∧ PartialGap (budget e) (fun n => n) ∧
      (∀ b, failsAt (budget e) (fun _ => 0) (budget e) b = false) := by
  obtain ⟨F,ok,inc,mat⟩ := ordinary false
  obtain ⟨e,V,d,v,same⟩ := common_budget ok
  have empty := fun b => zero_iff.mpr (d.direct b)
  have linear := v.verify same
  exact ⟨F,e,V,ok,inc,mat,d,v,same,empty,linear,resistant mat,
    realized mat empty,realized mat linear,zero_passes _⟩

theorem zero_width :
    ∃ F e, InP F ∧ (∀ n, Increasing (F n)) ∧ HasMatrix F ∧
      (∀ b, NFit (budget e) (fun _ => 0) b F) ∧ Resistant F ∧
      PartialGap (budget e) (fun _ => 0) := by
  obtain ⟨F,e,_,ok,inc,mat,_,_,_,empty,_,hard,gap,_⟩ := simultaneous
  exact ⟨F,e,ok,inc,mat,empty,hard,gap⟩

theorem identity_width :
    ∃ F e, InP F ∧ (∀ n, Increasing (F n)) ∧ HasMatrix F ∧
      (∀ b, NFit (budget e) (fun n => n) b F) ∧ Resistant F ∧
      PartialGap (budget e) (fun n => n) := by
  obtain ⟨F,e,_,ok,inc,mat,_,_,_,_,linear,hard,_,gap,_⟩ := simultaneous
  exact ⟨F,e,ok,inc,mat,linear,hard,gap⟩

/-- The same frame and width need not challenge every polynomial
opponent, even with double negation and the full tail of partial gaps. -/
theorem no_upgrade :
    ¬ ∀ (r : Frame) (q : Nat → Nat), Poly q → PartialGap r q →
      ∀ s, ¬ ¬ Challenge r q s :=
  fun upgrade => zero_width.elim fun _ hex => hex.elim fun e h =>
    upgrade (budget e) (fun _ => 0) (.constant 0) h.2.2.2.2.2 (budget e)
      (fun win => win.elim fun b hb => hb.elim fun F bad =>
        bad.2 (zero_dominated _ b F bad.1))

end PNP.Pure.Tape.Limit

#print axioms PNP.Pure.Tape.Limit.decider
#print axioms PNP.Pure.Tape.Limit.DeciderAt.raise
#print axioms PNP.Pure.Tape.Limit.DeciderAt.direct
#print axioms PNP.Pure.Tape.Limit.DeciderAt.verify
#print axioms PNP.Pure.Tape.Limit.common_budget
#print axioms PNP.Pure.Tape.Limit.zero_dominated
#print axioms PNP.Pure.Tape.Limit.zero_passes
#print axioms PNP.Pure.Tape.Limit.ordinary
#print axioms PNP.Pure.Tape.Limit.simultaneous
#print axioms PNP.Pure.Tape.Limit.zero_width
#print axioms PNP.Pure.Tape.Limit.identity_width
#print axioms PNP.Pure.Tape.Limit.no_upgrade
