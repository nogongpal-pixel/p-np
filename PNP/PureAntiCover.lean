import PNP.PureAntiTwin
import PNP.PureIndex

/-!
# A weaker sufficient condition at a single self-prefix

A cover need not protect a fixed list of columns. A rejecting program may
choose one word with a short inductive certificate. The propositional
double negation for finite tables can be removed on program inputs using
the Boolean interpretation of one fixed NP language.
-/

namespace PNP.Pure.Tape.TraceBound.Anti

variable {Q Γ A : Type} {n R : Nat} {x : Word n} {M : Machine Q Γ}
  {p : Nat → Nat}

theorem brief_known (legal : Legal M R) (read : Starts (code M R) x) :
    Known (Brief M x R (n+n)) := by
  obtain ⟨i,rep⟩ := Index.covers_np fixed_np
  have iff := (fixed_iff_brief legal read).symm.trans (rep n x)
  exact (known (Index.npListing i n x = true)).elim
    (fun h => .inl (iff.mpr h)) (fun no => .inr (fun h => no (iff.mp h)))

theorem realize_region (legal : Legal M R) (read : Starts (code M R) x)
    (exists_region : Nonempty (Region M x (n+n) A)) : Brief M x R (n+n) :=
  (brief_known legal read).elim id (fun no =>
    (excludes_region (fixed_size legal read) no exists_region).elim)

theorem shield_brief (legal : Legal M R) (read : Starts (code M R) x)
    (no : Rejects M x) (protect : Shield M x) : Brief M x R (n+n) :=
  (brief_known legal read).elim id (fun bad => (excludes_shield legal read no bad protect).elim)

def Coverable (M : Machine Q Γ) :=
  ∃ R, Legal M R ∧ (RejectPrefix M R →
    ∃ n, ∃ x : Word n, Starts (code M R) x ∧ Brief M x R (n+n))

theorem local_coverable (h : Local M) : Coverable M := by
  obtain ⟨R,legal,one⟩ := h
  refine ⟨R,legal,?_⟩
  intro all
  obtain ⟨n,x,read,protect⟩ := one all
  exact ⟨n,x,read,shield_brief legal read (all n x read) protect⟩

theorem no_coverable (ok : M.Decides p fixed) : ¬Coverable M := by
  rintro ⟨R,legal,one⟩
  obtain ⟨n,x,read,table⟩ := one (rejects_prefix legal ok)
  exact (fixed_lower M legal read (ok n x)).2 table

def HasCover (F : Family) :=
  ∃ (Q Γ : Type) (M : Machine Q Γ) (p : Nat → Nat), M.Decides p F ∧ Coverable M

def CoverPrinciple := ∀ F : Family, InP F → HasCover F

theorem restricted_cover : InNP fixed ∧ ¬HasCover fixed := by
  refine ⟨fixed_np,?_⟩
  rintro ⟨_,_,_,_,ok,c⟩
  exact no_coverable ok c

theorem conditional_cover (h : CoverPrinciple) : ¬PeqNP :=
  fun eq => restricted_cover.2 (h fixed ((eq fixed).mpr restricted_cover.1))

theorem specialized_cover : (InP fixed → HasCover fixed) ↔ ¬InP fixed :=
  ⟨fun h fast => restricted_cover.2 (h fast),fun no fast => (no fast).elim⟩

theorem negative_cover : ¬Coverable Probe.machine := by
  rintro ⟨R,legal,one⟩
  have all : RejectPrefix Probe.machine R := by
    intro n x _
    exact ⟨Probe.clock n,(Probe.decides_empty n x).1,Probe.no_positive x _⟩
  obtain ⟨n,x,read,small⟩ := one all
  exact Probe.no_brief legal (fixed_size legal read).2.2.1 (legal_long legal read) x small

theorem trace_condition (P : Machine Probe.State Probe.Ink → Prop)
    (invariant : ∀ M B, SameRuns M B → P M → P B)
    (sound : ∀ M, M.Decides Probe.clock (fun _ _ => False) → P M → Coverable M) : ¬P Probe.off :=
  fun yes => negative_cover (sound _ Probe.decides_empty (invariant _ _ Probe.same_runs yes))

end PNP.Pure.Tape.TraceBound.Anti

#print axioms PNP.Pure.Tape.TraceBound.Anti.brief_known
#print axioms PNP.Pure.Tape.TraceBound.Anti.realize_region
#print axioms PNP.Pure.Tape.TraceBound.Anti.shield_brief
#print axioms PNP.Pure.Tape.TraceBound.Anti.local_coverable
#print axioms PNP.Pure.Tape.TraceBound.Anti.no_coverable
#print axioms PNP.Pure.Tape.TraceBound.Anti.restricted_cover
#print axioms PNP.Pure.Tape.TraceBound.Anti.conditional_cover
#print axioms PNP.Pure.Tape.TraceBound.Anti.specialized_cover
#print axioms PNP.Pure.Tape.TraceBound.Anti.negative_cover
#print axioms PNP.Pure.Tape.TraceBound.Anti.trace_condition
