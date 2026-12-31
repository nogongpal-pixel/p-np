import PNP.PureConstantMachine

/-! The first decision, including an immediate halt at time zero. -/

namespace PNP.Pure.Tape.Constant

open Branch
open Branch.Switch (State Cell leftWrite)

theorem scan_first (f : Nat → Bool) (t : Nat) :
    (∃ u, u ≤ t ∧ f u = true ∧ ∀ j, j < u → f j = false) ∨
    (∀ u, u ≤ t → f u = false) := by
  induction t with
  | zero =>
    cases h : f 0 with
    | true => exact .inl ⟨0, Nat.le_refl _, h, fun _ e => (Nat.not_lt_zero _ e).elim⟩
    | false =>
      exact .inr fun u e => (congrArg f (Nat.eq_zero_of_le_zero e)).trans h
  | succ t ih =>
    cases ih with
    | inl z =>
      obtain ⟨u, e, k⟩ := z
      exact .inl ⟨u, Nat.le_succ_of_le e, k⟩
    | inr a =>
      cases h : f (t+1) with
      | true => exact .inl ⟨_, Nat.le_refl _, h, fun j e => a j (Nat.le_of_lt_succ e)⟩
      | false =>
        refine .inr ?_
        intro u le
        cases Nat.lt_or_eq_of_le le with
        | inl e => exact a u (Nat.le_of_lt_succ e)
        | inr e => exact (congrArg f e).trans h

variable {Q Γ R Δ : Type} {n t : Nat} (M : Machine Q Γ) (N : Machine R Δ)

theorem paired_put (x : Word n) (v : Nat → Γ) (i : Nat) (a : Γ) (j : Nat) :
    put (paired N x v) i (leftWrite (paired N x v i) a) j =
      paired N x (put v i a) j := by
  cases Nat.decEq j i with
  | isTrue e =>
    subst j
    rw [put_here]
    unfold paired
    rw [put_here]
    rfl
  | isFalse e =>
    rw [put_away _ _ e]
    unfold paired
    rw [put_away _ _ e]

theorem first_step (x : Word n) (z : Config Q Γ) (h : M.halted z.state = false) :
    Goes (machine M N) (.inr (.inl z.state)) z.head (paired N x z.cells)
      (.inr (.inl (M.step z).state)) (M.step z).head (paired N x (M.step z).cells) 1 := by
  let d := M.rule z.state (z.cells z.head)
  let a := paired N x z.cells
  have tick : Goes (machine M N) (.inr (.inl z.state)) z.head a
      (.inr (.inl d.next)) (advance z.head d.move) (put a z.head (leftWrite (a z.head) d.write)) 1 :=
    Goes.tick (d := d.move)
      (ite_eq_right (show ¬M.halted z.state = true from fun e => Bool.false_ne_true (h.symm.trans e)))
  exact tick.change (paired_put N x z.cells z.head d.write)

theorem first_run (x : Word n) (u : Nat)
    (early : ∀ j, j < u → M.halted (M.after x j).state = false) :
    Goes (machine M N) (machine M N).start 0 (incoming M N x)
      (.inr (.inl (M.after x u).state)) (M.after x u).head
      (paired N x (M.after x u).cells) (1+u) := by
  induction u with
  | zero => exact boot M N x
  | succ u ih =>
    exact (ih (fun j h => early j (Nat.lt_succ_of_lt h))).follow
      (first_step M N x (M.after x u) (early u (Nat.lt_succ_self _)))

theorem first_finish (x : Word n) (stop : M.halted (M.after x t).state = true) :
    ∃ i v, i ≤ t ∧ Goes (machine M N) (machine M N).start 0 (incoming M N x)
      (.inl (some (M.result x t))) i (paired N x v) (1+t+1) := by
  cases scan_first (fun j => M.halted (M.after x j).state) t with
  | inr a => exact (Bool.false_ne_true ((a t (Nat.le_refl _)).symm.trans stop)).elim
  | inl a =>
    obtain ⟨u, le, h, early⟩ := a
    let z := M.after x u
    have turn : Goes (machine M N) (.inr (.inl z.state)) z.head (paired N x z.cells)
        (.inl (some (M.accept z.state))) z.head (paired N x z.cells) 1 :=
      Goes.pass (d := .stay) (ite_eq_left h)
    have run := (first_run M N x u early).follow turn
    have e : M.result x t = M.accept z.state := congrArg M.accept (M.stable x h le)
    refine ⟨z.head, z.cells, Nat.le_trans (M.drift x u) le, ?_⟩
    rw [e]
    exact run.weaken (Nat.succ_le_succ (Nat.add_le_add_left le _))

end PNP.Pure.Tape.Constant

#print axioms PNP.Pure.Tape.Constant.scan_first
#print axioms PNP.Pure.Tape.Constant.paired_put
#print axioms PNP.Pure.Tape.Constant.first_step
#print axioms PNP.Pure.Tape.Constant.first_run
#print axioms PNP.Pure.Tape.Constant.first_finish
