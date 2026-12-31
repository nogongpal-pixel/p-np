import PNP.PureAntiControl

/-!
# Local paths starting at an actual checkpoint

The unmodified prefix may have any length u within the mode budget.
At most one mode is spent on each of its steps. Only after the specified
checkpoint may the hypothetical execution depart from the actual run.
-/

namespace PNP.Pure.Tape.TraceBound.Anti

variable {Q Γ A : Type} {n L k u t R : Nat} {x : Word n} {M : Machine Q Γ}
  {J : List Nat} (D : Tracker M x L A)

def checkpoint (v : A) (u : Nat) (ok : (M.after x u).head ≤ L) : Site A Q L :=
  (v,(M.after x u).state,⟨_,Nat.lt_succ_of_le ok⟩)

theorem barrier_segment (v : A) (lim : (M.after x u).head ≤ L)
    (load : ∀ i, i ≤ L → D.allows v (M.after x u).state (M.after x u).head i
      ((M.after x u).cells i))
    (safe : Barrier (Edge D) (checkpoint (M := M) (x := x) v u lim) (Breach D)) :
    Nonempty (Segment M x L u D.modes.length A) := by
  obtain ⟨S,base,good,step⟩ := safe
  let P (r : A) (q : Q) (h : Nat) := ∀ le : h ≤ L, S (r,q,⟨h,Nat.lt_succ_of_le le⟩)
  let rank (a : A) := @Index.address A D.eq a (v::D.modes)
  have small : ∀ a, rank a ≤ D.modes.length :=
    fun a => Nat.le_of_lt_succ (@Roster.address_lt A D.eq a (v::D.modes) (.tail _ (D.all a)))
  have injects : ∀ a b, rank a = rank b → a = b :=
    fun a b => @Roster.address_injective A D.eq a b (v::D.modes)
      (.tail _ (D.all a)) (.tail _ (D.all b))
  refine ⟨⟨rank,small,injects,v,ite_eq_left rfl,P,D.allows,fun _ => base,load,?_,?_⟩⟩
  · intro w s h a le visit read accept same
    exact good _ (visit le) ⟨a,read,accept,congrArg Instruction.next same,
      congrArg Instruction.write same,congrArg Index.direction (congrArg Instruction.move same)⟩
  · intro w s h a le visit read j hj motion
    refine ⟨D.update w s h a j,?_,D.carries w s h a le read j hj motion⟩
    intro bound
    exact step _ _ (visit le) ⟨a,read,motion,rfl,rfl⟩

theorem checkpoint_path (legal : Legal M R) (read : Starts (code M R) x)
    (ok : DiagonalTime.CorrectAt M fixed x t)
    (S : Tracker M x (n+n) A) (v : A) (lim : (M.after x u).head ≤ n+n)
    (load : ∀ i, i ≤ n+n → S.allows v (M.after x u).state (M.after x u).head i
      ((M.after x u).cells i))
    (room : u+S.modes.length ≤ n+n) :
    Escape (Edge S) (checkpoint (M := M) (x := x) v u lim) (Breach S)
      (S.modes.length * (M.states.length * (n+n+1))) := by
  letI := S.eq
  letI := M.stateEq
  have split := reach_or_barrier (nodes S) (nodes_all S) (Edge S) (edge_known S)
    (checkpoint (M := M) (x := x) v u lim) (Breach S) (breach_known S)
  rw [nodes_length] at split
  exact split.elim id (fun safe =>
    (no_segment legal read ok room (barrier_segment S v lim load safe)).elim)

theorem protected_after (legal : Legal M R) (read : Starts (code M R) x)
    (ok : DiagonalTime.CorrectAt M fixed x t)
    (unseen : n+n ∉ J) (bound : u + M.symbols.length ^ J.length ≤ n+n) :
    AnomalyAt M (M.after x u) (n+n) J := by
  obtain ⟨A,⟨W⟩⟩ := cache_exists M J
  let c := M.after x u
  have lim := Nat.le_trans (M.drift x u) (Nat.le_trans (Nat.le_add_right _ _) bound)
  have room : u+W.entries.length ≤ n+n := by rw [W.count]; exact bound
  exact from_escape W unseen (x := x) (c := c) (hc := lim)
    (checkpoint_path legal read ok (track W x unseen) (W.encode c.cells) lim
      (fun i _ mem => (W.law c.cells i mem).symm) room)

def Deviates (M : Machine Q Γ) (x : Word n) (u L : Nat) (J : List Nat) :=
  ∃ k, k ≤ M.symbols.length ^ J.length * (M.states.length * (L+1)) ∧
    ∃ s h f, Damage M (M.after x u) L J k s h f ∧
      ∃ a, (h ∈ J → a = f h) ∧ M.accept s = true ∧
        M.rule s a = ⟨s,a,.stay⟩ ∧ ¬ScanAt M x (u+k) s h a

theorem genuine_difference (stop : M.halted (M.after x t).state = true)
    (no : M.result x t = false) (bad : AnomalyAt M (M.after x u) L J) :
    Deviates M x u L J := by
  obtain ⟨k,le,s,h,f,path,a,law,yes,stay⟩ := bad
  refine ⟨k,le,s,h,f,path,a,law,yes,stay,?_⟩
  intro scan
  have impossible := quiet_scan stop no (u+k)
  dsimp only at impossible
  rw [scan.1,scan.2.1,scan.2.2] at impossible
  exact impossible yes stay

theorem positive_path (legal : Legal M R) (read : Starts (code M R) x)
    (ok : DiagonalTime.CorrectAt M fixed x t)
    (unseen : n+n ∉ J) (bound : u + M.symbols.length ^ J.length ≤ n+n) :
    Deviates M x u (n+n) J :=
  genuine_difference ok.1 (fixed_lower M legal read ok).1
    (protected_after legal read ok unseen bound)

end PNP.Pure.Tape.TraceBound.Anti

#print axioms PNP.Pure.Tape.TraceBound.Anti.barrier_segment
#print axioms PNP.Pure.Tape.TraceBound.Anti.checkpoint_path
#print axioms PNP.Pure.Tape.TraceBound.Anti.protected_after
#print axioms PNP.Pure.Tape.TraceBound.Anti.genuine_difference
#print axioms PNP.Pure.Tape.TraceBound.Anti.positive_path
