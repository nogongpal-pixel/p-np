import PNP.PureConstantFirst

/-! Closure of one-tape polynomial time under binary disjunction. -/

namespace PNP.Pure.Tape.Constant

open Branch

def delay (t : Nat) := 1 + t + 1 + (t+1)

variable {Q Γ R Δ : Type} {n t : Nat} (M : Machine Q Γ) (N : Machine R Δ)

theorem accepted (x : Word n) (stop : M.halted (M.after x t).state = true)
    (yes : M.result x t = true) (s : Nat) :
    (machine M N).halted ((machine M N).after x (delay t + s)).state = true ∧
    (machine M N).result x (delay t + s) = true := by
  obtain ⟨i, v, _, run⟩ := first_finish M N x stop
  rw [yes] at run
  have init : Matches ((machine M N).after x 0) (machine M N).start 0 (incoming M N x) :=
    ⟨rfl, rfl, fun _ => rfl⟩
  obtain ⟨u, le, h⟩ := run.run init
  have hit : (machine M N).halted ((machine M N).after x u).state = true :=
    congrArg (machine M N).halted h.1
  have bound : u ≤ delay t + s := by
    rw [Nat.zero_add] at le
    exact Nat.le_trans le (Nat.le_trans (Nat.le_add_right _ (t+1)) (Nat.le_add_right _ _))
  have late := (machine M N).stable x hit bound
  exact ⟨(congrArg (machine M N).halted late).trans hit,
    congrArg (machine M N).accept (late.trans h.1)⟩

theorem rejected (x : Word n) (stop : M.halted (M.after x t).state = true)
    (no : M.result x t = false) : Launch (right M N) x x (delay t) := by
  obtain ⟨i, v, bound, run⟩ := first_finish M N x stop
  rw [no] at run
  exact ⟨_, run.follow ((home M N x v i).weaken (Nat.succ_le_succ bound)),
    paired_tracks M N x v⟩

theorem union_p {F G : Family} (left : InP F) (other : InP G) :
    InP (fun n x => F n x ∨ G n x) := by
  obtain ⟨Q, Γ, A, T, p, a⟩ := left
  obtain ⟨R, Δ, B, S, q, b⟩ := other
  have one := Poly.constant 1
  have poly := ((((one.add p).add one).add (p.add one)).add q)
  refine ⟨_, _, machine A B, _, poly, ?_⟩
  intro n x
  obtain ⟨stop, eq⟩ := a n x
  cases bit : A.result x (T n) with
  | true =>
    obtain ⟨halt, yes⟩ := accepted A B x stop bit (S n)
    exact ⟨halt, fun _ => yes, fun _ => Or.inl (eq.mpr bit)⟩
  | false =>
    have done := (rejected A B x stop bit).decides b (Nat.le_refl _)
    have neg : ¬F n x := fun h => Bool.false_ne_true (bit.symm.trans (eq.mp h))
    exact ⟨done.1, fun alt => done.2.mp (alt.elim (fun h => (neg h).elim) id),
      fun yes => Or.inr (done.2.mpr yes)⟩

end PNP.Pure.Tape.Constant

#print axioms PNP.Pure.Tape.Constant.accepted
#print axioms PNP.Pure.Tape.Constant.rejected
#print axioms PNP.Pure.Tape.Constant.union_p
