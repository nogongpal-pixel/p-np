import PNP.PureMaxObstructionLoss
import PNP.PureBalanceGrowth

/-!
# One halted run at six times the input length

A fixed-time observation of a single run is enough for the Lift
construction. The machine need not be a decider on every input.
On an input of length 6*n the first n triples encode the original
word and the last n triples contribute no input bits.
-/

namespace PNP.Pure.Tape.Peak.Obstruction

open TraceBound Lift

variable {Q Γ : Type} {n k t i h c : Nat}

def scale (n : Nat) : Nat := width n n

theorem six (n : Nat) : scale n = 6*n := (Nat.mul_add 3 n n).trans (twice_three n)

theorem scale_poly : Poly scale :=
  (.constant 3 : Poly (fun _ => 3)).mul (Poly.variableN.add Poly.variableN)

theorem triple (x : Word n) (lt : i < n) :
    tag (stream (encode x n)) (3*i) = fixed (x ⟨i,lt⟩) := by
  have room : 3*n ≤ width n n := Nat.mul_le_mul_left 3 (Nat.le_add_right _ _)
  have ok := (cut_tag (line x) (full_tag room lt)).trans (at_label x i)
  exact ok.trans (dite_eq_left lt)

theorem decoded (x : Word n) :
    Same (takeWord (emitted (scale n) (stream (encode x n))) n) x := by
  intro i
  unfold takeWord emitted
  rw [triple x i.isLt,fixed_read]

variable (M : Machine Q Γ)

theorem follow {u : Stream} {a : Nat → Cell Γ} (len : k = 6*n)
    (good : ∀ j, j < n → valid (tag u (3*j)) = true)
    (halt : M.halted (M.after (takeWord (emitted k u) n) t).state = true)
    (sum : i+h = n) (work : Work M (emitted k u) i a)
    (zone : Zone u a (3*i) (edge i h 0) clearFace) :
    Stops (machine M) .read (3*i) a (M.result (takeWord (emitted k u) n) t)
      (allowance (fun _ => t) k h) := by
  induction h generalizing i a with
  | zero =>
    change i = n at sum
    subst i
    exact (launch M work zone halt).pad (launch_le (Poly.constant t) len)
  | succ h ih =>
    have total := len.trans (congrArg (fun j => 6*j+0) sum.symm)
    rcases round M work zone total with keep | stop
    · obtain ⟨_,_,travel,w,rest⟩ := keep
      have hit := ih ((Nat.succ_add i h).trans sum) w rest
      exact (hit.precede travel).pad (Nat.le_of_eq (allowance_step _ _ _))
    · have lt : i < n := Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_right (Nat.zero_lt_succ h)) sum
      exact (Bool.false_ne_true (stop.1.symm.trans (good i lt))).elim

theorem stretched (x : Word n) (halt : M.halted (M.after x t).state = true) :
    let y := encode x n
    let s := clock (fun _ => t) (scale n)
    (machine M).halted ((machine M).after y s).state = true ∧
      (machine M).result y s = M.result x t := by
  let y := encode x n
  have validAll : ∀ j, j < n → valid (tag (stream y) (3*j)) = true := by
    intro j lt
    rw [triple x lt]
    cases x ⟨j,lt⟩ <;> rfl
  have halts := (Window.halted_same M (decoded x) t).trans halt
  have size : edge 0 n 0 = scale n := (Nat.zero_add _).trans (six n).symm
  have zone : Zone (stream y) (initialized M y) 0 (edge 0 n 0) clearFace :=
    (congrArg (Zone (stream y) (initialized M y) 0 · clearFace) size).symm.mp (input_zone M y)
  have run := follow M (six n) validAll halts (Nat.zero_add n) (input_work M y _) zone
  have endRun := run.read (initial_match M y)
    (Nat.add_le_add_left (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (width_ge n n)) _) _)
  exact ⟨endRun.1,endRun.2.trans (result_eq M (decoded x) t)⟩

theorem overhead (n t : Nat) :
    clock (fun _ => t) n = clock (fun _ => 0) n + 3*t := by
  unfold clock allowance lastCost
  rw [Nat.add_right_comm (oneCost n) (3*t),Nat.add_assoc 1]
  rfl

theorem more_bits (c : Nat) (positive : 1 ≤ n) :
    (c+2)*n+2 ≤ (c+1)*scale n := by
  have left : (c+2)*n+2 ≤ (c+4)*n := by
    have two := Nat.le_trans (Nat.le_of_eq (Nat.mul_one 2).symm)
      (Nat.mul_le_mul_left 2 positive)
    exact Nat.le_trans (Nat.add_le_add_left two _)
      (Nat.le_of_eq (Pad.Prefix.factor (c+2) 2 n))
  have three : 3 ≤ (c+1)*5 := Nat.le_trans (by decide : 3 ≤ 5)
    (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
      (Nat.mul_le_mul_right 5 (Nat.zero_lt_succ c)))
  have amount : c+4 ≤ (c+1)*6 :=
    Nat.le_trans (Nat.add_le_add_left three (c+1))
      (Nat.le_of_eq (Nat.add_comm _ _))
  rw [six,← reassociate]
  exact Nat.le_trans left (Nat.mul_le_mul_right n amount)

theorem scaled_clock :
    ∃ H, ∀ n, H ≤ n → ∀ c : Nat,
      clock (fun _ => 2^((c+2)*n)) (scale n) ≤ 2^((c+1)*scale n) := by
  obtain ⟨H,large⟩ := Balance.eventual ((clock_poly (Poly.constant 0)).compose scale_poly)
  refine ⟨H+1,?_⟩
  intro n hn c
  have pos := Nat.le_trans (Nat.zero_lt_succ H) hn
  have le : n ≤ (c+2)*n :=
    Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
      (Nat.mul_le_mul_right n (Nat.zero_lt_succ _))
  have prep := Nat.le_trans (large n (Nat.le_of_succ_le hn))
    (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) le)
  let S := 2^((c+2)*n)
  have both : S + 3*S = 2^((c+2)*n+2) :=
    (Nat.add_comm _ _).trans ((Nat.succ_mul 3 S).symm.trans
      ((Nat.mul_comm _ _).trans (powers 2 _ 2)))
  rw [overhead]
  exact Nat.le_trans (Nat.add_le_add_right prep _)
    (Nat.le_trans (Nat.le_of_eq both)
      (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) (more_bits c pos)))

end PNP.Pure.Tape.Peak.Obstruction

#print axioms PNP.Pure.Tape.Peak.Obstruction.six
#print axioms PNP.Pure.Tape.Peak.Obstruction.scale_poly
#print axioms PNP.Pure.Tape.Peak.Obstruction.triple
#print axioms PNP.Pure.Tape.Peak.Obstruction.decoded
#print axioms PNP.Pure.Tape.Peak.Obstruction.follow
#print axioms PNP.Pure.Tape.Peak.Obstruction.stretched
#print axioms PNP.Pure.Tape.Peak.Obstruction.overhead
#print axioms PNP.Pure.Tape.Peak.Obstruction.more_bits
#print axioms PNP.Pure.Tape.Peak.Obstruction.scaled_clock
