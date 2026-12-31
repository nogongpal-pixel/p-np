import PNP.PureSharpBarrier
import PNP.PureSharpRate
import PNP.PureSharpFree
import PNP.PureSharpJoint

/-!
# The two-axis threshold for positive computation records

'joint_exact' gives the minimum cost of producing the whole saturated
vector on any selected axes. 'legal_exact' handles a weaker task: for
every consumer, some extension must work on legal head queries alone.
'flag_wires' gives an implementation with the exact latter overhead.

'Scan.sandwich' and 'strict_gap' locate a single unconditional example.
The local lower bound leaves a logarithmic excess above twice the
address parameter, and a common circuit has logarithmic excess too.
The example cannot yield the hypotheses of 'superlinear' or
'exponential'. Neither hypothesis is asserted for other machines.
-/

namespace PNP.Pure.Tape.TraceBound.Sharp

variable {s : Nat → Nat} {H : Nat}

theorem cofinal_floor (often : Cofinal s) (H : Nat) :
    ∃ n, H ≤ n ∧ Scan.budget n < s n := by
  obtain ⟨n,large,x,start,either⟩ := often _ _ Scan.machine 5 Scan.legal (H+5)
  have big := Nat.le_trans (Nat.le_add_left _ _) large
  have lower := (Scan.sandwich big).1 x start
  refine ⟨n,Nat.le_trans (Nat.le_add_right _ _) large,?_⟩
  cases either with
  | inl no => exact (no lower.1).elim
  | inr short =>
    obtain ⟨p,cost,valid⟩ := short
    exact Nat.lt_of_lt_of_le (lower.2.2 p valid) cost

theorem no_eventual_cap (low : ∀ n, H ≤ n → s n ≤ Scan.budget n) : ¬Cofinal s := by
  intro often
  obtain ⟨n,late,high⟩ := cofinal_floor often H
  exact Nat.not_le_of_lt high (low n late)

end PNP.Pure.Tape.TraceBound.Sharp

#print axioms PNP.Pure.Tape.TraceBound.Sharp.cofinal_floor
#print axioms PNP.Pure.Tape.TraceBound.Sharp.no_eventual_cap
