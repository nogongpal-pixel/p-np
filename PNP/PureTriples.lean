import PNP.PureTriplesRun

/-!
# Pulling back one Lift encoding to a padded input

The table is chosen once for all witness-length polynomials. Grouping
three source symbols into one leaves only one initial marking step of
overhead. The conclusion Works concerns the already padded configuration.
-/

namespace PNP.Pure.Tape.Pad

theorem triples_exact {Q Γ : Type} {G : Family} {p T : Nat → Nat}
    (A : Machine Q Γ) (check : A.Decides T G) (len : Poly p) (time : Poly T) :
    ∃ (R Δ : Type) (M : Machine R Δ) (fill : Δ),
      M.states.length = 3*A.states.length + 1 ∧
      M.symbols.length = 2*(A.symbols.length*(A.symbols.length*A.symbols.length)) ∧
      Poly (fun n => T (Lift.width n (p n))+1) ∧
      Works M fill p (fun n => T (Lift.width n (p n))+1)
        (fun n x => G (Lift.width n (p n)) (Lift.encode x (p n))) :=
  ⟨_,_,Triples.packed A,Triples.extra A,(Triples.sizes A).1,(Triples.sizes A).2,
    Triples.clock_poly time len,Triples.works A check p⟩

theorem triples {G : Family} {p : Nat → Nat} (check : InP G) (len : Poly p) :
    ∃ (Q Γ : Type) (M : Machine Q Γ) (fill : Γ) (t : Nat → Nat), Poly t ∧
      Works M fill p t (fun n x => G (Lift.width n (p n)) (Lift.encode x (p n))) := by
  obtain ⟨_,_,A,T,time,ok⟩ := check
  obtain ⟨Q,Γ,M,fill,_,_,bound,sim⟩ := triples_exact A ok len time
  exact ⟨Q,Γ,M,fill,_,bound,sim⟩

end PNP.Pure.Tape.Pad

#print axioms PNP.Pure.Tape.Pad.triples_exact
#print axioms PNP.Pure.Tape.Pad.triples
