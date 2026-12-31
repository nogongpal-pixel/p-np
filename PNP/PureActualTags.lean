import PNP.PureActualRun

/-!
# The three kinds of positive facts

The two trailing address fields are unused in record. Tag zero reads
the fixed zero guess, and tags above three cannot yield a true bit.
The forward direction only uses inclusion of the actual run. The
reverse direction is restricted to the exact written table.
-/

namespace PNP.Pure.Tape.TraceBound.Actual

open PNP.Pure.Tape.Universal PNP.Pure.Tape.Universal.TableauProof
open PNP.Pure.Tape.Index

variable {Q Γ : Type} {M : Machine Q Γ} {z : Data} {n L tag t i a b w : Nat} {x : Word n}

theorem mark_of_bit (seen : Marked M z L t (M.after (fullInput x) t)) (hi : i ≤ L)
    (bit : exactTable M x tag t i a b w = true) : Absent.Marked z tag t i a := by
  let c := M.after (fullInput x) t
  cases tag with
  | zero => exact (Bool.false_ne_true ((zero_bit n t).symm.trans bit)).elim
  | succ tag =>
    cases tag with
    | zero =>
      have eq : i = stateIndex M c.state := TableauProof.number.mp bit
      exact .inl ⟨rfl,eq.symm ▸ seen.1⟩
    | succ tag =>
      cases tag with
      | zero =>
        have eq : i = c.head := TableauProof.number.mp bit
        exact .inr (.inl ⟨rfl,eq.symm ▸ seen.2.1⟩)
      | succ tag =>
        cases tag with
        | zero =>
          have eq : a = symbolIndex M (c.cells i) := TableauProof.number.mp bit
          exact .inr (.inr ⟨rfl,eq.symm ▸ seen.2.2 i hi⟩)
        | succ _ => exact (Bool.false_ne_true bit).elim

theorem bit_of_mark (wr : Written z L (exactTable M x))
    (ht : t ≤ L) (hi : i ≤ L) (ha : a ≤ L) (hit : Absent.Marked z tag t i a) :
    exactTable M x tag t i a b w = true := by
  rcases hit with ⟨rfl,state⟩ | ⟨rfl,head⟩ | ⟨rfl,cell⟩
  · exact TableauProof.number.mpr ((recorded_state M wr ht hi).mp state)
  · exact TableauProof.number.mpr ((recorded_head M wr ht hi).mp head)
  · exact TableauProof.number.mpr ((recorded_cell M wr ht hi ha).mp cell)

variable {N m R S : Nat} {v : Word N} {y : Word m}

theorem within (room : 2^(n+1) ≤ L) (y : Word m) (k : Nat) : digitWord y n k ≤ L :=
  Nat.le_trans (Nat.le_of_lt (Address.digit_bound y n k)) room

theorem bit_forces (size : TableauProof.Fits M L R n)
    (prog : ProgramAt (Absent.data' v L R) R (describe M))
    (src : SourceAt (Absent.data' v L R) x) (h : Absent.Good v L R n)
    (room : 2^(n+1) ≤ L) (bit : readRecord M x n y = true) :
    Absent.Marked (Absent.data' v L R)
      (digitWord y n 0) (digitWord y n 1) (digitWord y n 2) (digitWord y n 3) :=
  mark_of_bit (b := digitWord y n 4) (w := digitWord y n 5)
    (contains_run size prog src h _ (within room y 1)) (within room y 2) bit

theorem marked_bit (wr : Written z L (exactTable M x)) (room : 2^(n+1) ≤ L)
    (hit : Absent.Marked z
      (digitWord y n 0) (digitWord y n 1) (digitWord y n 2) (digitWord y n 3)) :
    readRecord M x n y = true :=
  bit_of_mark wr (within room y 1) (within room y 2) (within room y 3) hit

end PNP.Pure.Tape.TraceBound.Actual

#print axioms PNP.Pure.Tape.TraceBound.Actual.mark_of_bit
#print axioms PNP.Pure.Tape.TraceBound.Actual.bit_of_mark
#print axioms PNP.Pure.Tape.TraceBound.Actual.within
#print axioms PNP.Pure.Tape.TraceBound.Actual.bit_forces
#print axioms PNP.Pure.Tape.TraceBound.Actual.marked_bit
