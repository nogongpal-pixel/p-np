import PNP.PureAbsent

/-!
# Positive marks without a final-state condition

An admissible record must contain the run on the given input and a
zero second half. It need not be functional. Conversely the exact
record of this run is admissible regardless of its acceptance bit.
-/

namespace PNP.Pure.Tape.TraceBound.Actual

open PNP.Pure.Tape.Universal PNP.Pure.Tape.Universal.TableauProof

variable {Q Γ : Type} {N L R n : Nat} {M : Machine Q Γ} {x : Word n} {z : Word N}

theorem zero_bit (n i : Nat) : Lift.stream (zeroWord n) i = false := by
  rcases Nat.lt_or_ge i n with lt | ge
  · exact Lift.in_word _ lt
  · exact outside _ _ (Nat.not_lt_of_ge ge)

theorem zero_guess (h : Absent.Good z L R n) :
    GuessAt (Absent.data' z L R) (zeroWord n) :=
  fun i hi => (h.1 _ hi).trans (zero_bit n i).symm

theorem contains_run (size : TableauProof.Fits M L R n)
    (prog : ProgramAt (Absent.data' z L R) R (Index.describe M))
    (src : SourceAt (Absent.data' z L R) x) (h : Absent.Good z L R n) :
    ∀ t, t ≤ L → Marked M (Absent.data' z L R) L t (M.after (fullInput x) t)
  | 0, _ => marked_load M size prog src (zero_guess h) h.2.1
  | t+1, le =>
    have prev := Nat.le_of_succ_le le
    have step := h.2.2 t prev le
    have here := Nat.le_trans (M.drift (fullInput x) t) prev
    have there := Nat.le_trans (M.drift (fullInput x) (t+1)) le
    marked_step M size prog _ here there (contains_run size prog src h t prev) step.1 step.2

theorem record_good (size : TableauProof.Fits M L R n)
    (prog : ProgramAt (Absent.data' z L R) R (Index.describe M))
    (src : SourceAt (Absent.data' z L R) x)
    (wr : Written (Absent.data' z L R) L (exactTable M x)) :
    Absent.Good z L R n :=
  ⟨fun i hi => (recorded_guess M size.1 wr i hi).trans (zero_bit n i),
    recorded_initial M size prog src wr,fun _ _ ht =>
      ⟨recorded_act M size.2.2.1 prog wr ht,recorded_keep M size.2.2.1 wr ht⟩⟩

end PNP.Pure.Tape.TraceBound.Actual

#print axioms PNP.Pure.Tape.TraceBound.Actual.zero_bit
#print axioms PNP.Pure.Tape.TraceBound.Actual.zero_guess
#print axioms PNP.Pure.Tape.TraceBound.Actual.contains_run
#print axioms PNP.Pure.Tape.TraceBound.Actual.record_good
