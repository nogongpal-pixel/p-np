import PNP.PureETimeBounds
import PNP.PurePadClosure

/-!
# The uniform single-tape class E

The same finite machine decides every input at its prescribed clock.
The two constants in the linear exponent are independent of the length.
-/

namespace PNP.Pure.Tape.TraceBound

def InE (F : Family) : Prop :=
  ∃ (Q Γ : Type) (M : Machine Q Γ) (c d : Nat), M.Decides (fun n => 2^(c*n+d)) F

variable {Q Γ : Type} {F G : Family} {t : Nat → Nat}

theorem InE.change (h : InE F) (same : ∀ n (x : Word n), G n x ↔ F n x) : InE G := by
  obtain ⟨U,V,A,c,d,check⟩ := h
  exact ⟨U,V,A,c,d,fun n x => ⟨(check n x).1,(same n x).trans (check n x).2⟩⟩

theorem InE.of_decides (M : Machine Q Γ) (time : ExpBound t) (ok : M.Decides t F) :
    InE F := by
  obtain ⟨c,d,all⟩ := time
  refine ⟨Q,Γ,M,c,d,?_⟩
  intro n x
  have stop := M.stable x (ok n x).1 (all n)
  exact ⟨(congrArg M.halted stop).trans (ok n x).1,
    (ok n x).2.trans (bit_congr (congrArg M.accept stop.symm))⟩

theorem in_e_of_p (h : InP F) : InE F := by
  obtain ⟨U,V,A,T,poly,check⟩ := h
  exact InE.of_decides A (ExpBound.of_poly poly) check

end PNP.Pure.Tape.TraceBound

#print axioms PNP.Pure.Tape.TraceBound.InE.change
#print axioms PNP.Pure.Tape.TraceBound.InE.of_decides
#print axioms PNP.Pure.Tape.TraceBound.in_e_of_p
