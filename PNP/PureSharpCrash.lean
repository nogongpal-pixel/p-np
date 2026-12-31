import PNP.PureSharpScan

/-!
# Extra assertions that force the absorbing rejection state

A configuration assembled out of marked facts need not be reachable.
The local rules still force every step of this configuration while
the head remains inside the recorded range.
-/

namespace PNP.Pure.Tape.TraceBound.Sharp.Scan

open Universal Universal.TableauProof

variable {m n L R i t : Nat} {c d : Cfg} {z : Data}

def Blocked (c : Cfg) :=
  (c.cells c.head).1 = true ∨
    (c.head ≠ 0 ∧ marked (c.cells c.head.pred) = false)

theorem no_restart (y : Word m) (pos : 0 < m) (live : 0 < t) :
    Blocked (machine.after y t) := by
  cases Nat.lt_or_ge t (m*2+1) with
  | inr late =>
    obtain ⟨done,head,cell⟩ := complete y pos
    have stop : machine.halted (machine.after y (m*2+1)).state = true :=
      congrArg machine.halted done
    have same := after_stop stop late
    left
    rw [same.2.1,head,same.2.2 m,cell]
    rfl
  | inl early =>
    obtain ⟨i,odd⟩ := parity t
    rw [← Nat.mul_two] at odd
    cases odd with
    | inl even =>
      subst t
      have here := Nat.le_of_mul_le_mul_right (Nat.le_of_lt_succ early) (Nat.zero_lt_succ 1)
      have start : 0 < i := Nat.pos_of_ne_zero fun eq => by
        subst i
        exact Nat.lt_irrefl 0 live
      have track := seeking y start here
      right
      exact ⟨fun eq => Nat.ne_of_lt start (eq.symm.trans track.2.1),track.2.2.1 _⟩
    | inr odd =>
      subst t
      have here : i < m := Nat.lt_of_not_ge fun gt =>
        Nat.not_le_of_lt early (Nat.succ_le_succ (Nat.mul_le_mul_right 2 gt))
      have track := probing y here
      left
      rw [track.2.1,track.2.2.1]
      rfl

theorem halted_step (bad : c.state = failure) : Alike (machine.step c) c := by
  have run : Goes c failure (c.cells c.head) .stay := by
    unfold Goes
    rw [bad]
    rfl
  obtain ⟨state,head,cell⟩ := next run
  refine ⟨state.trans bad.symm,head,?_⟩
  intro i
  if eq : i = c.head then
    subst i
    exact cell
  else
    exact untouched machine c eq


theorem transport_mark (same : Alike d c) (h : Marked machine z L t d) :
    Marked machine z L t c := by
  obtain ⟨hs,hh,all⟩ := h
  rw [same.1] at hs
  rw [same.2.1] at hh
  refine ⟨hs,hh,fun j hj => ?_⟩
  have v := all j hj
  dsimp only at v
  rw [same.2.2 j] at v
  exact v

theorem bad_mark (size : TableauProof.Fits machine L R n)
    (spec : ProgramAt z R (Index.describe machine)) (valid : Tableau z L R n)
    (h : Marked machine z L t c) (bound : c.head ≤ L) (late : t ≤ L)
    (bad : c.state = failure) : False := by
  have same := halted_step bad
  have all : ∀ j, t ≤ j → j ≤ L → Marked machine z L j c := by
    intro j hj
    induction hj with
    | refl => exact fun _ => h
    | @step j _ ih =>
      intro early
      have before := Nat.le_of_succ_le early
      have step := valid.2.1 j before early
      exact transport_mark same (marked_step machine size spec c bound
        (Nat.le_trans (Nat.le_of_eq same.2.1) bound) (ih before) step.1 step.2)
  have term := (all L late (Nat.le_refl _)).1
  rw [bad] at term
  have ok := state_le machine size.2.2.2.1 failure
  exact Bool.false_ne_true ((answer machine spec ok).mp (valid.2.2 _ ok term))

theorem crash_next {a : Origin.Pair} (size : TableauProof.Fits machine L R n)
    (spec : ProgramAt z R (Index.describe machine)) (valid : Tableau z L R n)
    (h : Marked machine z L t c) (bound : c.head ≤ L) (early : t < L)
    (run : Goes c failure a .stay) : False := by
  obtain ⟨bad,head,_⟩ := next run
  have step := valid.2.1 t (Nat.le_of_lt early) early
  have limit : (machine.step c).head ≤ L := Nat.le_trans (Nat.le_of_eq head) bound
  exact bad_mark size spec valid
    (marked_step machine size spec c bound limit h step.1 step.2) limit early bad

theorem probe_bad (size : TableauProof.Fits machine L R n)
    (spec : ProgramAt z R (Index.describe machine)) (valid : Tableau z L R n)
    (h : Marked machine z L t c) (bound : c.head ≤ L) (early : t < L)
    (state : c.state = probe) (no : marked (c.cells c.head) = false) : False := by
  refine crash_next (a := c.cells c.head) size spec valid h bound early ?_
  unfold Goes
  rw [state]
  exact ite_eq_right (fun e => Bool.false_ne_true (no.symm.trans e))

theorem restart_bad (size : TableauProof.Fits machine L R n)
    (spec : ProgramAt z R (Index.describe machine)) (valid : Tableau z L R n)
    (h : Marked machine z L t c) (bound : c.head ≤ L) (space : t+2 ≤ L)
    (state : c.state = first) (block : Blocked c) : False := by
  have early := Nat.le_of_succ_le space
  if yes : (c.cells c.head).1 = true then
    refine crash_next (a := c.cells c.head) size spec valid h bound early ?_
    unfold Goes
    rw [state]
    exact ite_eq_left yes
  else
    obtain ⟨ne,clean⟩ := block.resolve_left yes
    have run : Goes c probe marker .left := by
      unfold Goes
      rw [state]
      exact ite_eq_right yes
    obtain ⟨nextState,head,_⟩ := next run
    have limit : (machine.step c).head ≤ L :=
      Nat.le_trans (Nat.le_of_eq head) (Nat.le_trans (Nat.pred_le _) bound)
    have step := valid.2.1 t (Nat.le_of_succ_le early) early
    refine probe_bad size spec valid
      (marked_step machine size spec c bound limit h step.1 step.2) limit space nextState ?_
    change _ = c.head.pred at head
    rw [head,untouched machine c (Nat.ne_of_lt (Nat.pred_lt ne))]
    exact clean

end PNP.Pure.Tape.TraceBound.Sharp.Scan

#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.no_restart
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.halted_step
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.transport_mark
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.bad_mark
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.crash_next
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.probe_bad
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.restart_bad
