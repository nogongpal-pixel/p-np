import PNP.PureTraceFlat

/-!
# Single-bit queries at all address lengths

A word of length m specifies six coordinates of width m/12+1. Surplus
positions are ignored. At short lengths the stream supplies false for
missing positions. The standard machine header is fixed in advance.
-/

namespace PNP.Pure.Tape.TraceBound

open PNP.Pure.Tape.Universal

def Raw {Q Γ : Type} (M : Machine Q Γ) (R : Nat) : Family :=
  fun m y =>
    let n := m/12
    readRecord M (standard (code M R) n) n y = true

theorem raw_iff {Q Γ : Type} (M : Machine Q Γ) (R : Nat) {m : Nat} (y : Word m) :
    Raw M R m y ↔ readRecord M (standard (code M R) (m/12)) (m/12) y = true :=
  Iff.rfl

end PNP.Pure.Tape.TraceBound

#print axioms PNP.Pure.Tape.TraceBound.raw_iff
