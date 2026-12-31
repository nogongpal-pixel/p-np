import PNP.PureAntiRounds
import PNP.PureTraceTimed

/-!
# Quadratic time and all the required snapshots
-/

namespace PNP.Pure.Tape.TraceBound.Anti.Probe

variable {c : Cfg} {i n t : Nat} {x : Word n}

theorem continue_at (x : Word n) (t j : Nat) :
    machine.after x (t+j) = run (machine.after x t) j := by
  induction j with
  | zero => rfl
  | succ _ ih => exact congrArg tick ih

theorem next_word (pos : 0 < n) (x : Word n) :
    Here (machine.after x 1) .place 1 ∧
    (machine.after x 1).cells 0 = .origin ∧ Fresh (machine.after x 1) 1 n := by
  have beginning : Here (machine.load x) .boot 0 := ⟨rfl,rfl⟩
  have read : (machine.load x).cells 0 = .bit (x ⟨0,pos⟩) := dite_eq_left pos
  obtain ⟨here,delta⟩ := transition beginning read
    (show rule .boot (.bit (x ⟨0,pos⟩)) = ⟨.place,.origin,.right⟩ from rfl)
  refine ⟨here,delta.1,?_⟩
  intro i hi
  have safe : (machine.after x 1).cells i = (machine.load x).cells i :=
    delta.2 i (Nat.ne_of_lt hi).symm
  rw [safe]
  exact ⟨fun le => ⟨x ⟨i,le⟩,dite_eq_left le⟩,fun le => dite_eq_right (Nat.not_lt_of_ge le)⟩

theorem first_front (long : 2 ≤ n) (x : Word n) : Front n 1 (machine.after x 2) := by
  obtain ⟨here,left,free⟩ := next_word (Nat.le_trans (by decide : 1 ≤ 2) long) x
  obtain ⟨b,read⟩ := (free 1 (Nat.le_refl _)).1 long
  obtain ⟨next,delta⟩ := transition here read
    (show rule .place (.bit b) = ⟨.fill,.first .one,.right⟩ from rfl)
  have more : Fresh (machine.after x 1) 2 n :=
    fun _ le => free _ (Nat.le_trans (by decide : 1 ≤ 2) le)
  exact ⟨next,⟨(delta.2 0 (Nat.ne_of_lt (Nat.zero_lt_succ _))).trans left,
    fun _ hi low => (Nat.not_lt_of_ge hi low).elim⟩,delta.1,keeps_fresh more (by decide) delta⟩

theorem advance_front (x : Word n) (hi : 0 < i) (room : i+1 ≤ n) :
    ∃ t, Front n i (machine.after x t) := by
  induction i with
  | zero => exact (Nat.lt_irrefl _ hi).elim
  | succ i ih =>
    cases i with
    | zero => exact ⟨2,first_front room x⟩
    | succ i =>
      have pos := Nat.zero_lt_succ i
      obtain ⟨t,now⟩ := ih pos (Nat.le_of_succ_le room)
      refine ⟨t+span (i+1),?_⟩
      rw [continue_at]
      exact round pos room now

theorem seen (x : Word n) (hi : 0 < i) (room : i+1 < n) (d : Color) :
    ∃ t, Snapshot n i d (machine.after x t) := by
  obtain ⟨t,now⟩ := advance_front x hi (Nat.le_of_lt room)
  cases d with
  | one =>
    refine ⟨t+enter i,?_⟩
    rw [continue_at]
    exact place_pair hi room now
  | two =>
    refine ⟨t+(enter i+again i),?_⟩
    rw [continue_at]
    exact at_two hi room now
  | three =>
    refine ⟨t+(enter i+again i+again i),?_⟩
    rw [continue_at]
    exact at_three hi room now

theorem progress {k : Nat} (hi : 0 < i) (room : i+1 ≤ n) (left : n ≤ i+k)
    (now : Front n i c) : ∃ t, t ≤ k * span n ∧ Done (run c t) := by
  induction k generalizing i c with
  | zero => exact (Nat.not_lt_of_ge left room).elim
  | succ k ih =>
    have limit := lengths_increase span_poly (Nat.le_of_succ_le room)
    rw [Nat.succ_mul, Nat.add_comm]
    rcases Nat.lt_or_ge (i+1) n with more | last
    · have next : n ≤ i+1+k := by
        rw [Nat.succ_add]
        exact left
      obtain ⟨t,le,done⟩ := ih (Nat.zero_lt_succ _) more next (round hi more now)
      refine ⟨span i + t,Nat.add_le_add limit le,?_⟩
      rw [run_add]
      exact done
    · have short : enter i ≤ span i :=
        Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      exact ⟨enter i,Nat.le_trans short (Nat.le_trans limit (Nat.le_add_right _ _)),
        finish_pair now last⟩

def clock (n : Nat) := 3 + n * span n

theorem clock_poly : Poly clock :=
  .add (.constant 3) (.mul .variableN span_poly)

theorem within (x : Word n) : ∃ t, t ≤ clock n ∧ Done (machine.after x t) := by
  cases n with
  | zero =>
    have read : (machine.load x).cells 0 = .blank := rfl
    obtain ⟨next,_⟩ := transition (show Here (machine.load x) .boot 0 from ⟨rfl,rfl⟩) read
      (show rule .boot .blank = ⟨.stop,.blank,.stay⟩ from rfl)
    exact ⟨1,Nat.le_trans (by decide : 1 ≤ 3) (Nat.le_add_right _ _),next⟩
  | succ n =>
    cases n with
    | zero =>
      obtain ⟨here,left,free⟩ := next_word (Nat.zero_lt_succ _) x
      have read := (free _ (Nat.le_refl _)).2 (Nat.le_refl _)
      obtain ⟨next,delta⟩ := transition here read
        (show rule .place .blank = ⟨.finish,.blank,.left⟩ from rfl)
      have origin := (delta.2 0 (Nat.ne_of_lt (Nat.zero_lt_succ _))).trans left
      exact ⟨3,Nat.le_add_right _ _,(transition next origin
        (show rule .finish .origin = ⟨.stop,.origin,.stay⟩ from rfl)).1⟩
    | succ j =>
      have long : 2 ≤ j+2 := Nat.le_add_left _ _
      obtain ⟨t,le,done⟩ := progress (Nat.zero_lt_succ 0) long (Nat.le_add_left _ 1)
        (first_front long x)
      refine ⟨2+t,Nat.add_le_add (by decide : 2 ≤ 3) le,?_⟩
      rw [continue_at]
      exact done

theorem done (x : Word n) : Done (machine.after x (clock n)) := by
  obtain ⟨t,le,atEnd⟩ := within x
  have stop : machine.halted (machine.after x t).state = true := congrArg machine.halted atEnd.1
  have eq := after_stop stop le
  exact ⟨eq.1.trans atEnd.1,eq.2.1.trans atEnd.2⟩

theorem decides_empty : machine.Decides clock (fun _ _ => False) := by
  intro n x
  have eq := (done x).1
  exact ⟨congrArg machine.halted eq,⟨False.elim,fun yes =>
    Bool.false_ne_true ((congrArg machine.accept eq).symm.trans yes)⟩⟩

theorem timely : Timely machine :=
  ⟨clock,clock_poly,fun _ _ => (decides_empty _ _).1⟩

end PNP.Pure.Tape.TraceBound.Anti.Probe

#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.continue_at
#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.next_word
#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.first_front
#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.advance_front
#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.seen
#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.progress
#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.clock_poly
#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.within
#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.done
#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.decides_empty
#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.timely
