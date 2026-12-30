import PNP.PureJourney
import PNP.PureLiftRule

/-!
# Simulating a machine on every third tape cell

The work track is read only at multiples of three. Left motion at
the boundary still represents the clamped left motion of the source.
-/

namespace PNP.Pure.Tape.Lift

variable {Q Γ : Type} (M : Machine Q Γ) {n : Nat}

theorem back3 (i : Nat) : (3*i).pred.pred.pred = 3*i.pred := by
  cases i <;> rfl

theorem leftTwo (r : Q) (i : Nat) (a : Nat → Cell Γ) :
    Goes (machine M) (.runLeft r false) (3*i).pred a (.simulate r) (3*i.pred) a 2 := by
  have first : Goes (machine M) (.runLeft r false) (3*i).pred a
      (.runLeft r true) (3*i).pred.pred a 1 := Goes.pass (d := .left) rfl
  have second : Goes (machine M) (.runLeft r true) (3*i).pred.pred a
      (.simulate r) (3*i).pred.pred.pred a 1 := Goes.pass (d := .left) rfl
  exact back3 i ▸ first.follow second

theorem rightTwo (r : Q) (i : Nat) (a : Nat → Cell Γ) :
    Goes (machine M) (.runRight r false) (3*i+1) a (.simulate r) (3*(i+1)) a 2 := by
  have first : Goes (machine M) (.runRight r false) (3*i+1) a
      (.runRight r true) (3*i+2) a 1 := Goes.pass (d := .right) rfl
  have second : Goes (machine M) (.runRight r true) (3*i+2) a
      (.simulate r) (3*i+3) a 1 := Goes.pass (d := .right) rfl
  exact first.follow second

theorem stride (q : Q) (i : Nat) (a : Nat → Cell Γ) (u : Instruction Q Γ)
    (eq : M.rule q (a (3*i)).2.2 = u) :
    Goes (machine M) (.simulate q) (3*i) a (.simulate u.next)
      (3*(advance i u.move)) (put a (3*i) (data (a (3*i)) u.write)) 3 := by
  have step : (machine M).rule (.simulate q) (a (3*i)) =
      ⟨nextRun u.next u.move, data (a (3*i)) u.write, u.move⟩ :=
    congrArg (fun r : Instruction Q Γ =>
      Instruction.mk (nextRun r.next r.move) (data (a (3*i)) r.write) r.move) eq
  have first := Goes.tick (a := a) (i := 3*i) step
  cases u with
  | mk r w d =>
    cases d with
    | left => exact first.follow (leftTwo M r i _)
    | right => exact first.follow (rightTwo M r i _)
    | stay => exact first.weaken (Nat.le_succ_of_le (Nat.le_succ _))

def Tracks (a : Nat → Cell Γ) (c : Config Q Γ) :=
  ∀ j, (a (3*j)).2.2 = c.cells j

theorem updated {a : Nat → Cell Γ} {c : Config Q Γ} (h : Tracks a c) :
    Tracks (put a (3*c.head) (data (a (3*c.head))
      (M.rule c.state (c.cells c.head)).write)) (M.step c) := by
  intro j
  by_cases eq : j = c.head
  · subst j
    exact (congrArg (fun v : Cell Γ => v.2.2) (put_here _ _ _)).trans (ite_eq_left rfl).symm
  · have diff : 3*j ≠ 3*c.head := fun same =>
      eq (Nat.le_antisymm
        (Nat.le_of_mul_le_mul_left (Nat.le_of_eq same) (Nat.zero_lt_succ _))
        (Nat.le_of_mul_le_mul_left (Nat.le_of_eq same.symm) (Nat.zero_lt_succ _)))
    exact (congrArg (fun v : Cell Γ => v.2.2) (put_away _ _ diff)).trans
      ((h j).trans (ite_eq_right eq).symm)

theorem run {a : Nat → Cell Γ} (x : Word n) (h : Tracks a (M.load x)) (t : Nat) :
    ∃ b, Goes (machine M) (.simulate M.start) 0 a (.simulate (M.after x t).state)
      (3*(M.after x t).head) b (3*t) ∧ Tracks b (M.after x t) := by
  induction t with
  | zero => exact ⟨a, Goes.same _ _ _ _, h⟩
  | succ t ih =>
    obtain ⟨b, past, track⟩ := ih
    let c := M.after x t
    have eq := congrArg (M.rule c.state) (track c.head)
    exact ⟨_, past.follow (stride M c.state c.head b _ eq), updated M track⟩

end PNP.Pure.Tape.Lift

#print axioms PNP.Pure.Tape.Lift.stride
#print axioms PNP.Pure.Tape.Lift.updated
#print axioms PNP.Pure.Tape.Lift.run
