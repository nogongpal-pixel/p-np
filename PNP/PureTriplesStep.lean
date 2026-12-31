import PNP.PureTriplesMachine

/-!
# One ordinary step corresponds to one step on the grouped tape

The relation identifies every simulated position, even off the input.
The two non-addressed components of the written block, as well as its
origin marker, are preserved.
-/

namespace PNP.Pure.Tape.Pad.Triples

variable {Q Γ : Type} {a : Nat → Block Γ} {b : Nat → Γ}

def Origin (a : Nat → Block Γ) := ∀ i, (a i).1 = decide (i = 0)

def Agrees (a : Nat → Block Γ) (b : Nat → Γ) :=
  ∀ i r, read (a i) r = b (place i r)

theorem Origin.updated (h : Origin a) (i : Nat) (w : Γ) (r : Offset) :
    Origin (put a i (replace (a i) w r)) := by
  intro j
  by_cases hit : j = i
  · subst j
    exact (congrArg Prod.fst (put_here _ _ _)).trans ((replace_mark _ _ _).trans (h i))
  · exact (congrArg Prod.fst (put_away _ _ hit)).trans (h j)

theorem Agrees.updated (h : Agrees a b) (i : Nat) (w : Γ) (r : Offset) :
    Agrees (put a i (replace (a i) w r)) (put b (place i r) w) := by
  intro j s
  by_cases hit : j = i
  · subst j
    refine (congrArg (fun z => read z s) (put_here _ _ _)).trans ?_
    by_cases same : s = r
    · subst s
      exact (replace_here _ _ _).trans (put_here _ _ _).symm
    · have ne : place i s ≠ place i r := fun eq => same (place_injective eq).2
      exact (replace_away _ _ _ _ same).trans ((h i s).trans (put_away _ _ ne).symm)
  · have ne : place j s ≠ place i r := fun eq => hit (place_injective eq).1
    exact (congrArg (fun z => read z s) (put_away _ _ hit)).trans
      ((h j s).trans (put_away _ _ ne).symm)

def Sim (d : Config (Phase Q) (Block Γ)) (z : Config Q Γ) :=
  ∃ r, d.state = some (z.state,r) ∧ z.head = place d.head r ∧
    Origin d.cells ∧ Agrees d.cells z.cells

variable {d : Config (Phase Q) (Block Γ)} {z : Config Q Γ}

theorem Sim.outputs (h : Sim d z) (test : Q → Bool) :
    observe test d.state = test z.state :=
  h.elim fun _ run => congrArg (observe test) run.1

theorem Sim.step (h : Sim d z) (M : Machine Q Γ) :
    Sim ((packed M).step d) (M.step z) := by
  obtain ⟨r,state,head,origin,agree⟩ := h
  let cell := d.cells d.head
  let src := M.rule z.state (z.cells z.head)
  let shift := turn cell.1 r src.move
  have scanned : read cell r = z.cells z.head :=
    (agree d.head r).trans (congrArg z.cells head.symm)
  have act : (packed M).rule d.state cell = translate cell r src :=
    (congrArg (fun p => rule M p cell) state).trans
      (congrArg (translate cell r) (congrArg (M.rule z.state) scanned))
  have motion : ((packed M).step d).head = advance d.head shift.2 :=
    congrArg (advance d.head) (congrArg Instruction.move act)
  have written : ((packed M).step d).cells = put d.cells d.head (replace cell src.write r) :=
    congrArg (put d.cells d.head) (congrArg Instruction.write act)
  refine ⟨shift.1,congrArg Instruction.next act,?_,?_,?_⟩
  · exact (congrArg (fun j => advance j src.move) head).trans
      ((turn_correct d.head r src.move _ (origin d.head)).symm.trans
        (congrArg (fun j => place j shift.1) motion.symm))
  · rw [written]
    exact origin.updated d.head src.write r
  · rw [written]
    have next := agree.updated d.head src.write r
    rw [← head] at next
    exact next

end PNP.Pure.Tape.Pad.Triples

#print axioms PNP.Pure.Tape.Pad.Triples.Origin.updated
#print axioms PNP.Pure.Tape.Pad.Triples.Agrees.updated
#print axioms PNP.Pure.Tape.Pad.Triples.Sim.outputs
#print axioms PNP.Pure.Tape.Pad.Triples.Sim.step
