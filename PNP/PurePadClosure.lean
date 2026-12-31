import PNP.PurePadPullback
import PNP.PureTriples
import PNP.PureCrossResistant
import PNP.PureWindowSpan

/-!
# Uniform pullback along all three encodings

Preprocessing depends on the width polynomial, and the simulated
machine is fixed across all input lengths. Its bound includes the
cost of producing the extra cells.
-/

namespace PNP.Pure.Tape.Transfer

open Window

variable {F G : Family} {p q : Nat → Nat}

theorem change_family (h : InP F) (same : ∀ n (x : Word n), G n x ↔ F n x) : InP G := by
  obtain ⟨Q,Γ,M,T,poly,test⟩ := h
  exact ⟨Q,Γ,M,T,poly,fun n x =>
    ⟨(test n x).1,(same n x).trans (test n x).2⟩⟩

def preimage (F : Family) (p : Nat → Nat) : Family :=
  fun n x => F (Lift.width n (p n)) (Lift.encode x (p n))

theorem preimage_p (h : InP F) (len : Poly p) : InP (preimage F p) := by
  obtain ⟨Q,Γ,M,fill,t,poly,ok⟩ := Pad.triples h len
  exact Pad.pullback M fill len poly ok

theorem once (code : Lift.Embeds G F p) (len : Poly p) (h : InP F) : InP G :=
  change_family (preimage_p h len) code

theorem thrice (code : Triangle.Embeds G F p) (len : Poly p) (h : InP F) : InP G :=
  change_family (preimage_p (preimage_p (preimage_p h Poly.variableN) Poly.variableN) len) code

def Target (F : Family) :=
  AtWidth F (fun n => n) ∧ (∀ n, Increasing (F n)) ∧ Triangle.HasMatrix F

theorem of_width (w : AtWidth F q) (len : Poly q) : InNP F := by
  obtain ⟨V,check,spec⟩ := w
  exact ⟨V,q,check,len,spec⟩

theorem target_np (h : Target F) : InNP F := of_width h.1 Poly.variableN

theorem transfer (np : InNP G) :
    ∃ F p, Target F ∧ Poly p ∧ Poly (fun n => Triangle.encodedLength n (p n)) ∧
      Triangle.Embeds G F p ∧ (InP F → InP G) ∧ (Small F → Small G) := by
  obtain ⟨V,q,v,len,spec⟩ := np
  obtain ⟨Q,Γ,M,T,poly,check⟩ := v
  have code := Triangle.triple_iff M poly check spec
  exact ⟨Triangle.H M T,q,
    ⟨Bounds.exact_width M poly check,Triangle.H_increasing M poly check,
      Triangle.matrix M poly check⟩,len,Triangle.encoded_poly len,
    code,thrice code len,Triangle.small_preimage M poly check len spec⟩

theorem restricted :
    PeqNP ↔ ∀ F, Target F → InP F := by
  constructor
  · intro eq F h
    exact (eq F).mpr (target_np h)
  · intro cases G
    refine ⟨p_subset_np,fun np => ?_⟩
    obtain ⟨F,_,h,_,_,_,back,_⟩ := transfer np
    exact back (cases F h)

theorem target_witness :
    Witness ↔ ∃ F, Target F ∧ ¬InP F := by
  constructor
  · rintro ⟨G,np,hard⟩
    obtain ⟨F,_,h,_,_,_,back,_⟩ := transfer np
    exact ⟨F,h,fun test => hard (back test)⟩
  · rintro ⟨F,h,hard⟩
    exact ⟨F,target_np h,hard⟩

theorem target_circuit :
    (∃ G, InNP G ∧ ¬Small G) ↔ ∃ F, Target F ∧ ¬Small F := by
  constructor
  · rintro ⟨G,np,hard⟩
    obtain ⟨F,_,h,_,_,_,_,back⟩ := transfer np
    exact ⟨F,h,fun test => hard (back test)⟩
  · rintro ⟨F,h,hard⟩
    exact ⟨F,target_np h,hard⟩

end PNP.Pure.Tape.Transfer

#print axioms PNP.Pure.Tape.Transfer.change_family
#print axioms PNP.Pure.Tape.Transfer.preimage_p
#print axioms PNP.Pure.Tape.Transfer.once
#print axioms PNP.Pure.Tape.Transfer.thrice
#print axioms PNP.Pure.Tape.Transfer.of_width
#print axioms PNP.Pure.Tape.Transfer.target_np
#print axioms PNP.Pure.Tape.Transfer.transfer
#print axioms PNP.Pure.Tape.Transfer.restricted
#print axioms PNP.Pure.Tape.Transfer.target_witness
#print axioms PNP.Pure.Tape.Transfer.target_circuit
