import PNP.PurePadPolynomial

/-!
# Removing a polynomial suffix of identical tape symbols

The simulated machine can use any symbol as the fill, including blank
or an input code. The preparation routine knows the polynomial in
advance. Its resulting finite machine and polynomial time bound are
fixed independently of the input length.
-/

namespace PNP.Pure.Tape.Pad

theorem pullback {Q Γ : Type} (M : Machine Q Γ) (fill : Γ)
    {p t : Nat → Nat} {F : Family} (len : Poly p) (clock : Poly t)
    (ok : Works M fill p t F) : InP F :=
  (Prefix.polynomial_ready (Poly.variableN.add len)).2 M (Prefix.padded M fill) clock
    (Prefix.padded_seed M fill ok)

end PNP.Pure.Tape.Pad

#print axioms PNP.Pure.Tape.Pad.pullback
