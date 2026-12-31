import PNP.PureAntiWrap

/-!
# The handoff occurs at the origin on the untouched input
-/

namespace PNP.Pure.Tape.TraceBound.Anti.Wrap

open Universal.TableauProof

variable {Q Γ : Type} (M : Machine Q Γ) {v : Wide Q Γ}
  {c : Probe.Cfg} {f : Nat → Γ} {n t : Nat} {x : Word n}

theorem shadow_future (proj : Shadow c v) (free : Spare v f)
    (live : (Probe.run c t).state ≠ .stop) :
    Shadow (Probe.run c t) (future (machine M) v t) ∧ Spare (future (machine M) v t) f := by
  induction t with
  | zero => exact ⟨proj,free⟩
  | succ t ih =>
    have go : (Probe.run c t).state ≠ .stop :=
      fun last => live (persistent Probe.machine last rfl (Nat.le_succ _))
    exact shadow_tick M (ih go).1 (ih go).2 go

theorem shadow_at (live : (Probe.machine.after x t).state ≠ .stop) :
    Shadow (Probe.machine.after x t) ((machine M).after x t) ∧
    Spare ((machine M).after x t) (M.load x).cells := by
  induction t with
  | zero => exact shadow_load M x
  | succ t ih =>
    have go : (Probe.machine.after x t).state ≠ .stop := by
      intro stop
      have term : Probe.machine.halted (Probe.machine.after x t).state = true :=
        congrArg Probe.machine.halted stop
      exact live ((Probe.machine.stable x term (Nat.le_succ _)).trans stop)
    exact shadow_tick M (ih go).1 (ih go).2 go

def Ready (x : Word n) (v : Wide Q Γ) :=
  v.state = .inl .stop ∧ v.head = 0 ∧ Spare v (M.load x).cells

theorem ready (done : Probe.Done (Probe.machine.after x t)) :
    ∃ j, j ≤ t ∧ Ready M x ((machine M).after x j) := by
  induction t with
  | zero => exact Probe.State.noConfusion done.1
  | succ k ih =>
    if stop : (Probe.machine.after x k).state = .stop then
      have term : Probe.machine.halted (Probe.machine.after x k).state = true :=
        congrArg Probe.machine.halted stop
      have head := (after_stop term (Nat.le_succ _)).2.1
      obtain ⟨j,le,ok⟩ := ih ⟨stop,head.symm.trans done.2⟩
      exact ⟨j,Nat.le_succ_of_le le,ok⟩
    else
      obtain ⟨first,second⟩ := shadow_at M stop
      obtain ⟨next,free⟩ := shadow_tick M first second stop
      exact ⟨k+1,Nat.le_refl _,next.1.trans (congrArg Sum.inl done.1),
        next.2.1.trans done.2,free⟩

theorem handoff (ok : Ready M x v) : Active (M.load x) ((machine M).step v) := by
  have inst : (machine M).rule v.state (v.cells v.head) =
      ⟨.inr M.start,v.cells v.head,.stay⟩ := by
    rw [ok.1]
    rfl
  refine ⟨congrArg Instruction.next inst,
    (congrArg (fun a : Instruction (Control Q) (Symbol Γ) => advance v.head a.move) inst).trans
      ok.2.1,?_⟩
  intro i
  if eq : i = v.head then
    subst i
    have same := (changed (machine M) v).trans (congrArg Instruction.write inst)
    exact (congrArg Prod.snd same).trans (ok.2.2 _)
  else
    exact (congrArg Prod.snd (untouched (machine M) v eq)).trans (ok.2.2 _)

theorem active_step {y : Config Q Γ} (ok : Active y v) :
    Active (M.step y) ((machine M).step v) := by
  let r := M.rule y.state (y.cells y.head)
  have inst : (machine M).rule v.state (v.cells v.head) =
      ⟨.inr r.next,((v.cells v.head).1,r.write),r.move⟩ := by
    rw [ok.1]
    have defn : (machine M).rule (.inr y.state) (v.cells v.head) =
        (let s := M.rule y.state (v.cells v.head).2
         ⟨.inr s.next,((v.cells v.head).1,s.write),s.move⟩) := rfl
    rw [defn,ok.2.1,ok.2.2 y.head]
  refine ⟨congrArg Instruction.next inst,
    congr (congrArg advance ok.2.1) (congrArg Instruction.move inst),?_⟩
  intro i
  if eq : i = v.head then
    subst i
    have here := (changed (machine M) v).trans (congrArg Instruction.write inst)
    exact (congrArg Prod.snd here).trans
      ((changed M y).symm.trans (congrArg (M.step y).cells ok.2.1.symm))
  else
    have ne : i ≠ y.head := fun h => eq (h.trans ok.2.1.symm)
    exact (congrArg Prod.snd (untouched (machine M) v eq)).trans
      ((ok.2.2 _).trans (untouched M y ne).symm)

theorem active_at (ok : Ready M x ((machine M).after x t)) (k : Nat) :
    Active (M.after x k) ((machine M).after x (t+1+k)) := by
  induction k with
  | zero => exact handoff M ok
  | succ _ ih => exact active_step M ih

def time (p : Nat → Nat) (n : Nat) := Probe.clock n + 1 + p n

theorem time_poly {p : Nat → Nat} (poly : Poly p) : Poly (time p) :=
  .add (.add Probe.clock_poly (.constant 1)) poly

theorem decides {F : Family} {p : Nat → Nat} (ok : M.Decides p F) :
    (machine M).Decides (time p) F := by
  intro n x
  obtain ⟨j,le,arrived⟩ := ready M (Probe.done x)
  have matched := (active_at M arrived (p n)).1
  have limit : j+1+p n ≤ time p n := Nat.add_le_add_right (Nat.succ_le_succ le) _
  have halted : (machine M).halted ((machine M).after x (j+1+p n)).state = true :=
    (congrArg (machine M).halted matched).trans (ok _ x).1
  have both := ((machine M).stable x halted limit).trans matched
  exact ⟨(congrArg (machine M).halted both).trans (ok _ x).1,
    (ok _ x).2.trans (bit_congr (congrArg (machine M).accept both)).symm⟩

end PNP.Pure.Tape.TraceBound.Anti.Wrap

#print axioms PNP.Pure.Tape.TraceBound.Anti.Wrap.shadow_future
#print axioms PNP.Pure.Tape.TraceBound.Anti.Wrap.shadow_at
#print axioms PNP.Pure.Tape.TraceBound.Anti.Wrap.ready
#print axioms PNP.Pure.Tape.TraceBound.Anti.Wrap.handoff
#print axioms PNP.Pure.Tape.TraceBound.Anti.Wrap.active_step
#print axioms PNP.Pure.Tape.TraceBound.Anti.Wrap.active_at
#print axioms PNP.Pure.Tape.TraceBound.Anti.Wrap.time_poly
#print axioms PNP.Pure.Tape.TraceBound.Anti.Wrap.decides
