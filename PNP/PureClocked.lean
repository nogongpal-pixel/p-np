import PNP.PureClockedRun

/-!
# Total simulation on a padded word

A supplied block of p(n) tokens suffices to observe the given machine's
answer bit after p(n) transitions. Producing the block from a plain input
is a separate obligation.
-/

namespace PNP.Pure.Tape.Pad

variable {Q Γ : Type} {p : Nat → Nat}

theorem Clocked.poly_timeout (poly : Poly p) :
    Poly (fun n => Clocked.timeout n (p n)) :=
  have width := Poly.variableN.add poly
  have one := Poly.constant 1
  ((((one.add width).add one).add width).add one).mul (poly.add one)

theorem Clocked.works (M : Machine Q Γ) (p : Nat → Nat) :
    Works (Clocked.machine M) (Clocked.token M) p (fun n => Clocked.timeout n (p n))
      (fun n x => M.result x (p n) = true) :=
  fun n x =>
    have eq := Clocked.result M x (p n)
    ⟨congrArg (Clocked.machine M).halted eq,
      bit_congr (congrArg (Clocked.machine M).accept eq).symm⟩

theorem total {Q Γ : Type} (M : Machine Q Γ) {p : Nat → Nat} (poly : Poly p) :
    ∃ (R Δ : Type) (B : Machine R Δ) (fill : Δ) (t : Nat → Nat),
      Poly t ∧ Works B fill p t (fun n x => M.result x (p n) = true) :=
  ⟨_,_,Clocked.machine M,Clocked.token M,_,Clocked.poly_timeout poly,Clocked.works M p⟩

end PNP.Pure.Tape.Pad

#print axioms PNP.Pure.Tape.Pad.Clocked.poly_timeout
#print axioms PNP.Pure.Tape.Pad.Clocked.works
#print axioms PNP.Pure.Tape.Pad.total
