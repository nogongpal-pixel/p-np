import PNP.PurePackProgram

/-!
# Polynomial circuit size under a fixed packed prefix

For a size bound S, the new bound at length n is
S (packLength R n (g n)) + n. This statement uses one circuit per
input length and makes no assumption on how those circuits are chosen.
-/

namespace PNP.Pure.Tape.Universal

theorem pack_small (R : Nat) (d : Index.Description) {g : Nat → Nat} {F : Family}
    (len : Poly g) (h : Small F) :
    Small (fun n x => F (packLength R n (g n)) (pack R d x (g n))) := by
  obtain ⟨S,size,programs⟩ := h
  refine ⟨_,(size.compose (packLength_poly len R)).add .variableN,?_⟩
  intro n
  obtain ⟨p,bound,solves⟩ := programs (packLength R n (g n))
  obtain ⟨q,cost,_,_,correct⟩ := PackCost.transfer R d n (g n) solves
  exact ⟨q,Nat.le_trans (Nat.le_of_eq cost) (Nat.add_le_add_right bound n),correct⟩


end PNP.Pure.Tape.Universal

#print axioms PNP.Pure.Tape.Universal.pack_small
