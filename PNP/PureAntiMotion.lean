import PNP.PureAntiProbe

/-!
# The two sweeps of the example machine
-/

namespace PNP.Pure.Tape.TraceBound.Anti.Probe

open Universal.TableauProof

variable {c e : Cfg} {i j h n : Nat} {s u : State} {a b : Ink} {d : Color}

abbrev tick (c : Cfg) := machine.step c
abbrev run (c : Cfg) := future machine c

def SameCells (c e : Cfg) := ∀ i, e.cells i = c.cells i
def Change (c e : Cfg) (h : Nat) (a : Ink) :=
  e.cells h = a ∧ ∀ i, i ≠ h → e.cells i = c.cells i

theorem transition {m : Move} (atHead : Here c s h) (read : c.cells h = a)
    (inst : rule s a = ⟨u,b,m⟩) :
    Here (tick c) u (advance h m) ∧ Change c (tick c) h b := by
  have act : machine.rule s a = ⟨u,b,m⟩ := inst
  have seen := read_rule machine atHead.1 atHead.2 read
  rw [act] at seen
  refine ⟨seen,?_,fun k ne => untouched machine c
    (fun eq => ne (eq.trans atHead.2))⟩
  have loaded := congr (congrArg machine.rule atHead.1)
    ((congrArg c.cells atHead.2).trans read)
  exact (congrArg (tick c).cells atHead.2.symm).trans
    ((changed machine c).trans (congrArg Instruction.write (loaded.trans act)))

theorem unchanged (delta : Change c e h a) (same : c.cells h = a) :
    SameCells c e := by
  intro j
  if eq : j = h then
    subst j
    exact delta.1.trans same.symm
  else
    exact delta.2 j eq

theorem from_tick (c : Cfg) (t : Nat) : run c (t+1) = run (tick c) t := by
  induction t with
  | zero => rfl
  | succ _ ih => exact congrArg tick ih

theorem run_add (c : Cfg) (m k : Nat) : run c (m+k) = run (run c m) k := by
  induction k with
  | zero => rfl
  | succ _ ih => exact congrArg tick ih

theorem scan_out (here : Here c .seek 0) (strip : Strip c i) :
    Here (run c i) .seek i ∧ SameCells c (run c i) := by
  induction i with
  | zero => exact ⟨here,fun _ => rfl⟩
  | succ i ih =>
    obtain ⟨cur,eq⟩ := ih ⟨strip.1,fun k hk hi => strip.2 k hk (Nat.lt_succ_of_lt hi)⟩
    have inst : rule .seek ((run c i).cells i) =
        ⟨.seek,(run c i).cells i,.right⟩ := by
      rw [eq]
      cases i with
      | zero => rw [strip.1]; rfl
      | succ i => rw [strip.2 _ (Nat.zero_lt_succ i) (Nat.lt_succ_self _)]; rfl
    obtain ⟨next,delta⟩ := transition cur rfl inst
    exact ⟨next,fun k => (unchanged delta rfl k).trans (eq k)⟩

theorem scan_home (here : Here c s i) (origin : c.cells 0 = .origin)
    (clear : ∀ j, 0 < j → j ≤ i → c.cells j ≠ .origin)
    (last : rule s .origin = ⟨u,.origin,.stay⟩)
    (prev : ∀ a, a ≠ .origin → rule s a = ⟨s,a,.left⟩) :
    Here (run c (i+1)) u 0 ∧ SameCells c (run c (i+1)) := by
  induction i generalizing c with
  | zero =>
    obtain ⟨next,delta⟩ := transition here origin last
    exact ⟨next,unchanged delta origin⟩
  | succ i ih =>
    have inst := prev _ (clear _ (Nat.zero_lt_succ i) (Nat.le_refl _))
    obtain ⟨next,delta⟩ := transition here rfl inst
    have eq := unchanged delta rfl
    obtain ⟨home,tape⟩ := ih next ((eq _).trans origin) (by
      intro j hj le h
      exact clear j hj (Nat.le_succ_of_le le) ((eq j).symm.trans h))
    rw [from_tick]
    exact ⟨home,fun k => (tape k).trans (eq k)⟩

theorem clear_track (strip : Strip c i) (first : c.cells i = .first d) :
    ∀ j, 0 < j → j ≤ i → c.cells j ≠ .origin := by
  intro j hj le no
  rcases Nat.lt_or_eq_of_le le with low | eq
  · exact Ink.noConfusion ((strip.2 j hj low).symm.trans no)
  · subst j
    exact Ink.noConfusion (first.symm.trans no)

theorem back_home (here : Here c .back i) (pair : PairAt c n i d) :
    Snapshot n i d (run c (i+1)) := by
  obtain ⟨home,tape⟩ := scan_home (u := .seek) here pair.1.1
    (clear_track pair.1 pair.2.1) rfl (fun _ ne => ite_eq_right ne)
  refine ⟨home,⟨(tape _).trans pair.1.1,fun j hj le =>
    (tape _).trans (pair.1.2 j hj le)⟩,(tape _).trans pair.2.1,
    (tape _).trans pair.2.2.1,?_⟩
  intro j hj
  rw [tape]
  exact pair.2.2.2 j hj

theorem done_home (here : Here c .finish i) (origin : c.cells 0 = .origin)
    (clear : ∀ j, 0 < j → j ≤ i → c.cells j ≠ .origin) :
    Done (run c (i+1)) :=
  (scan_home (u := .stop) here origin clear rfl (fun _ ne => ite_eq_right ne)).1

theorem at_first (here : Here c .seek 0) (strip : Strip c i) (first : c.cells i = .first d) :
    Here (run c (i+1)) (.expect d) (i+1) ∧
      Change c (run c (i+1)) i (firstOut d) := by
  obtain ⟨out,same⟩ := scan_out here strip
  obtain ⟨cur,delta⟩ := transition out ((same _).trans first)
    (show rule .seek (.first d) = ⟨.expect d,firstOut d,.right⟩ from rfl)
  exact ⟨cur,delta.1,fun j ne => (delta.2 j ne).trans (same j)⟩

theorem off_color (here : Here c .seek 0) (strip : Strip c i)
    (first : c.cells i = .first d) (wrong : c.cells (i+1) ≠ .second d) :
    (run c (i+2)).state = .pass := by
  obtain ⟨cur,delta⟩ := at_first here strip first
  have cell := delta.2 (i+1) (Nat.succ_ne_self i)
  exact (transition cur cell (mismatch_rule wrong)).1.1

end PNP.Pure.Tape.TraceBound.Anti.Probe

#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.transition
#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.unchanged
#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.from_tick
#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.run_add
#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.scan_out
#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.scan_home
#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.clear_track
#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.back_home
#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.done_home
#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.at_first
#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.off_color
