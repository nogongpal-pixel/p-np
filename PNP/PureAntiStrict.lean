import PNP.PureAnti
import PNP.PureAntiMaskPath

/-!
# Strict weakening for individual implementations

One-mode covers can coexist with a failure of every permitted choice of
protected columns. This separates the two restrictions on implementations.
It does not separate the associated language classes.
-/

namespace PNP.Pure.Tape.TraceBound.Anti

variable {n R : Nat} {x : Word n}

theorem masked_legal : Legal (Mask.machine Probe.machine) 12 :=
  ⟨by decide,by decide,by decide⟩

theorem masked_negative : (Mask.machine Probe.machine).Decides Probe.clock (fun _ _ => False) :=
  Mask.empty Probe.machine (fun _ x => (Probe.decides_empty _ x).1)

theorem masked_unprotected (legal : Legal (Mask.machine Probe.machine) R)
    (read : Starts (code (Mask.machine Probe.machine) R) x) :
    ¬Shield (Mask.machine Probe.machine) x := by
  intro protects
  have old := Mask.shield (Probe.no_positive x) protects
  have size := fixed_size legal read
  have states := legal.2.1
  have symbols := legal.2.2
  rw [Mask.count_states] at states
  rw [Mask.count_symbols] at symbols
  have spec : Legal Probe.machine R :=
    ⟨legal.1,Nat.le_of_succ_le states,Nat.le_of_succ_le symbols⟩
  have tooBig := Probe.no_brief spec size.2.2.1 (legal_long legal read) x
  have rejects : Rejects Probe.machine x :=
    ⟨Probe.clock n,(Probe.decides_empty n x).1,Probe.no_positive x _⟩
  obtain ⟨t,stop,no⟩ := rejects
  obtain ⟨u,J,small,bound,safe⟩ := old
  exact safe (after_lower ⟨Nat.le_refl _,spec.1,size.2.2.1,spec.2⟩ tooBig stop no
    (fun mem => Nat.lt_irrefl _ (small _ mem)) bound)

theorem strict_implementation :
    Poly Probe.clock ∧
    (Mask.machine Probe.machine).Decides Probe.clock (fun _ _ => False) ∧
    Coverable (Mask.machine Probe.machine) ∧ ¬Local (Mask.machine Probe.machine) := by
  refine ⟨Probe.clock_poly,masked_negative,Mask.coverable _ masked_legal,?_⟩
  rintro ⟨R,legal,one⟩
  have all : RejectPrefix (Mask.machine Probe.machine) R := by
    intro n x _
    exact ⟨Probe.clock n,(masked_negative n x).1,
      Bool.eq_false_iff.mpr ((masked_negative n x).2.mpr)⟩
  obtain ⟨n,x,read,protect⟩ := one all
  exact masked_unprotected legal read protect

theorem has_cover_of_local {F : Family} (assumeLocal : HasLocal F) : HasCover F := by
  obtain ⟨Q,Γ,M,p,ok,pr⟩ := assumeLocal
  exact ⟨Q,Γ,M,p,ok,local_coverable pr⟩

theorem principle_of_normalization (norm : Normalization) : CoverPrinciple :=
  fun F fast => has_cover_of_local (norm F fast)

end PNP.Pure.Tape.TraceBound.Anti

#print axioms PNP.Pure.Tape.TraceBound.Anti.masked_legal
#print axioms PNP.Pure.Tape.TraceBound.Anti.masked_negative
#print axioms PNP.Pure.Tape.TraceBound.Anti.masked_unprotected
#print axioms PNP.Pure.Tape.TraceBound.Anti.strict_implementation
#print axioms PNP.Pure.Tape.TraceBound.Anti.has_cover_of_local
#print axioms PNP.Pure.Tape.TraceBound.Anti.principle_of_normalization
