import PNP.PurePadClosure
import PNP.PureClocked
import PNP.PureBranch

/-!
# Total clocked observations, and one language for a finite roster

We read the accept bit after the whole clock. It is defined even when
the original machine never halts. A physical clock and its preparation
give a total decider for the resulting language.
-/

namespace PNP.Pure.Tape.Transfer

open Window Roster

variable {F G : Family} {p q : Nat → Nat} {r s : Frame}

theorem clocked {Q Γ : Type} (M : Machine Q Γ) (time : Poly p) :
    InP (fun n x => M.result x (p n) = true) := by
  obtain ⟨R,Δ,B,fill,t,poly,ok⟩ := Pad.total M time
  exact Pad.pullback B fill time poly ok

theorem shown_width (v : Entry) (r : Frame) (q : Nat → Nat) :
    AtWidth (shownBy v r q) q :=
  ⟨_,clocked v.machine r.bound,verify_iff v.machine r q⟩

theorem shown_np (v : Entry) (r : Frame) (len : Poly q) : InNP (shownBy v r q) :=
  of_width (shown_width v r q) len

theorem merge (left : InNP F) (right : InNP G) :
    ∃ H, InNP H ∧ (InP H → InP F ∧ InP G) := by
  obtain ⟨L,_,u,_,_,_,a,_⟩ := transfer left
  obtain ⟨R,_,v,_,_,_,b,_⟩ := transfer right
  obtain ⟨H,check,back⟩ := Branch.join u.1 v.1
  exact ⟨H,check,fun h => ⟨a (back h).1,b (back h).2⟩⟩

def Covers (es : List Entry) (r : Frame) (q : Nat → Nat) (s : Frame) :=
  ∀ v ∈ es, ∀ b, DFit s b (shownBy v r q)

theorem pool (es : List Entry) (r : Frame) (len : Poly q) :
    ∃ H, InNP H ∧ (InP H → ∃ s, Covers es r q s) := by
  induction es with
  | nil =>
    refine ⟨_,p_subset_np Alternating.linear,fun _ => ⟨budget 0,?_⟩⟩
    intro v mem
    cases mem
  | cons v es ih =>
    obtain ⟨H,np,back⟩ := ih
    obtain ⟨K,check,both⟩ := merge (shown_np v r len) np
    refine ⟨K,check,fun fast => ?_⟩
    obtain ⟨s,first⟩ := global_d (both fast).1
    obtain ⟨t,rest⟩ := back (both fast).2
    refine ⟨Window.join s t,?_⟩
    intro w mem b
    cases mem with
    | head => exact (first b).weaken (inc_left s t)
    | tail _ h => exact (rest w h b).weaken (inc_right s t)

theorem dominates (h : Covers (entries r.cap) r q s) : Dominates r q s := by
  intro b F fit
  obtain ⟨v,mem,_,agree⟩ := fit.entry
  exact (h v mem b).transfer agree

theorem test_language (r : Frame) (len : Poly q) :
    ∃ F, Target F ∧ (InP F → ∃ s, Dominates r q s) := by
  obtain ⟨H,np,back⟩ := pool (entries r.cap) r len
  obtain ⟨F,_,t,_,_,_,ret,_⟩ := transfer np
  exact ⟨F,t,fun h => (back (ret h)).elim fun s all => ⟨s,dominates all⟩⟩

end PNP.Pure.Tape.Transfer

#print axioms PNP.Pure.Tape.Transfer.clocked
#print axioms PNP.Pure.Tape.Transfer.shown_width
#print axioms PNP.Pure.Tape.Transfer.shown_np
#print axioms PNP.Pure.Tape.Transfer.merge
#print axioms PNP.Pure.Tape.Transfer.pool
#print axioms PNP.Pure.Tape.Transfer.dominates
#print axioms PNP.Pure.Tape.Transfer.test_language
