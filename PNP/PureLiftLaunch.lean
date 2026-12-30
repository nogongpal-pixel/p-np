import PNP.PureLiftWork
import PNP.PureLiftStride

/-!
# Finishing the preparation and interpreting a bounded run
-/

namespace PNP.Pure.Tape

variable {Q Γ : Type} {M : Machine Q Γ} {q r : Q}
variable {a b : Nat → Γ} {i j t u n : Nat} {v : Bool}

def Stops (M : Machine Q Γ) (q : Q) (i : Nat) (a : Nat → Γ) (v : Bool) (t : Nat) :=
  ∃ r j b, Goes M q i a r j b t ∧ M.halted r = true ∧ M.accept r = v

theorem Stops.pad (h : Stops M q i a v t) (le : t ≤ u) : Stops M q i a v u := by
  obtain ⟨r,j,b,run,yes⟩ := h
  exact ⟨r,j,b,run.weaken le,yes⟩

theorem Stops.precede (h : Stops M r j b v t) (path : Goes M q i a r j b u) :
    Stops M q i a v (u+t) := by
  obtain ⟨z,k,c,run,yes⟩ := h
  exact ⟨z,k,c,path.follow run,yes⟩

theorem Stops.read {x : Word n} {s : Nat} (h : Stops M q i a v t)
    (atStart : Matches (M.after x s) q i a) (le : s+t ≤ u) :
    M.halted (M.after x u).state = true ∧ M.result x u = v := by
  obtain ⟨r,j,b,path,done,accept⟩ := h
  obtain ⟨w,lim,here⟩ := path.run atStart
  have halt : M.halted (M.after x w).state = true := (congrArg M.halted here.1).trans done
  have eq := M.stable x halt (Nat.le_trans lim le)
  exact ⟨(congrArg M.halted eq).trans halt,
    (congrArg M.accept (eq.trans here.1)).trans accept⟩

namespace Lift

variable (M) {a : Nat → Cell Γ} {z s : Stream}

theorem home (work : Work M z i a) (j : Nat) :
    Goes (machine M) .home j a (.simulate M.start) 0 a (j+1) := by
  have walk : Goes (machine M) .home j a .home 0 a j := by
    apply Goes.left _ _ _ (Nat.zero_le _)
    intro k pos _
    have off : ¬(a k).1 = true :=
      fun h => Nat.ne_of_gt pos ((truth _).mp ((work.origin k).symm.trans h))
    exact ite_eq_right off
  have origin : (a 0).1 = true := (work.origin 0).trans ((truth _).mpr rfl)
  exact walk.follow (Goes.pass (d := .stay) (ite_eq_left origin))

theorem finished_bits (work : Work M z i a) : Tracks a (M.load (takeWord z i)) := by
  intro j
  apply (work.bits j).trans
  by_cases lt : j < i
  · have cell : (M.load (takeWord z i)).cells j = M.code (z j) := dite_eq_left lt
    exact (ite_eq_left lt).trans cell.symm
  · have cell : (M.load (takeWord z i)).cells j = M.blank := dite_eq_right lt
    exact (ite_eq_right lt).trans cell.symm

theorem home_step (c : Cell Γ) (h : c.2.1 = .blank) :
    (machine M).rule .read c = ⟨.home, c, .stay⟩ := by
  obtain ⟨x,y,z⟩ := c
  change y = .blank at h
  subst y
  rfl

theorem launch (work : Work M z i a) (zone : Zone s a (3*i) (3*i) clearFace)
    (halt : M.halted (M.after (takeWord z i) t).state = true) :
    Stops (machine M) .read (3*i) a (M.result (takeWord z i) t) (1+(3*i+1)+3*t) := by
  have begin := Goes.pass (a := a) (i := 3*i) (home_step M _ (zone.beyond _ (Nat.le_refl _)))
  obtain ⟨b, body, _⟩ := run M _ (finished_bits M work) t
  exact ⟨_, _, b, (begin.follow (home M work _)).follow body, halt, rfl⟩

end Lift
end PNP.Pure.Tape

#print axioms PNP.Pure.Tape.Stops.read
#print axioms PNP.Pure.Tape.Lift.home
#print axioms PNP.Pure.Tape.Lift.launch
