import PNP.PureCrossPath

/-!
# Aligning the next crossing of two finite runs

During a visit to side b the other half of the tape stays fixed.
The dormant run can be advanced up to its next crossing without
changing the half that will supply the next visit of the joined run.
-/

namespace PNP.Pure.Tape.Cross

variable {Q Γ : Type} {c : Nat} {b : Bool} {A B Z : Config Q Γ}

def Pointer (Z A : Config Q Γ) := Z.state = A.state ∧ Z.head = A.head

def Half (c : Nat) (b : Bool) (Z A : Config Q Γ) :=
  ∀ i, side c i = b → Z.cells i = A.cells i

theorem Half.symm (h : Half c b Z A) : Half c b A Z := fun i w => (h i w).symm

theorem Half.trans (h : Half c b Z A) (g : Half c b A B) : Half c b Z B :=
  fun i w => (h i w).trans (g i w)

theorem opposite (b : Bool) : (!b) ≠ b :=
  match b with
  | true => Bool.false_ne_true
  | false => fun h => Bool.false_ne_true h.symm

variable (M : Machine Q Γ)

theorem idle (here : side c A.head = b) : Half c (!b) (M.step A) A :=
  fun _ pos => ite_eq_right fun h =>
    opposite b (pos.symm.trans ((congrArg (side c) h).trans here))

theorem active (here : side c A.head = b) (atHead : Pointer Z A)
    (cells : Half c b Z A) :
    Pointer (M.step Z) (M.step A) ∧ Half c b (M.step Z) (M.step A) :=
  have read : Z.cells Z.head = A.cells A.head :=
    (congrArg Z.cells atHead.2).trans (cells _ here)
  have same := congr (congrArg M.rule atHead.1) read
  have moved := congr (congrArg advance atHead.2) (congrArg Instruction.move same)
  ⟨⟨congrArg Instruction.next same, moved⟩,
   fun i w =>
    if h : i = A.head then
      (ite_eq_left (h.trans atHead.2.symm)).trans
        ((congrArg Instruction.write same).trans (ite_eq_left h).symm)
    else
      (ite_eq_right (fun e => h (e.trans atHead.2))).trans
        ((cells i w).trans (ite_eq_right h).symm)⟩

theorem local_step (t : Nat) (h : side c A.head = side c (M.step A).head) :
    route M c (t+1) A = route M c t (M.step A) :=
  ite_eq_left h

theorem crossing_step (t : Nat) (h : side c A.head ≠ side c (M.step A).head) :
    route M c (t+1) A = (M.step A).state :: route M c t (M.step A) :=
  ite_eq_right h

/-- Advance the dormant run to the first recorded arrival.
The destination state and cell are determined, while every cell
on the destination side retains its original value. -/
theorem chase (c : Nat) (b : Bool) (q : Q) (tail : List Q) :
    ∀ (t : Nat) (B : Config Q Γ), side c B.head = b →
      route M c t B = q :: tail →
      ∃ u, u < t ∧ ∃ D : Config Q Γ,
        D.head = gate c b ∧ D.state = q ∧ Half c (!b) D B ∧
        route M c u D = tail ∧ finish M u D = finish M t B
  | 0, _, _, h => nomatch (show ([] : List Q) = q :: tail from h)
  | t+1, B, here, h =>
    if same : side c B.head = side c (M.step B).head then
      (chase c b q tail t (M.step B) (same.symm.trans here)
        ((local_step M t same).symm.trans h)).elim fun u hu =>
        hu.2.elim fun D hd =>
          ⟨u, Nat.lt_succ_of_lt hu.1, D, hd.1, hd.2.1,
           hd.2.2.1.trans (idle M here), hd.2.2.2⟩
    else
      have recorded := List.cons.inj ((crossing_step M t same).symm.trans h)
      ⟨t, Nat.lt_succ_self _, M.step B,
       (movement M B same).1.trans (congrArg (gate c) here),
       recorded.1, idle M here, recorded.2, rfl⟩

end PNP.Pure.Tape.Cross

#print axioms PNP.Pure.Tape.Cross.Half.symm
#print axioms PNP.Pure.Tape.Cross.Half.trans
#print axioms PNP.Pure.Tape.Cross.opposite
#print axioms PNP.Pure.Tape.Cross.idle
#print axioms PNP.Pure.Tape.Cross.active
#print axioms PNP.Pure.Tape.Cross.local_step
#print axioms PNP.Pure.Tape.Cross.crossing_step
#print axioms PNP.Pure.Tape.Cross.chase
