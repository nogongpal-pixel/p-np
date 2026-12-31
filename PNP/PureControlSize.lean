import PNP.PureControlRun

/-!
# Exact finite control and key list sizes

The compiled machine has one label per primitive occurrence and two exits.
Its heads are numbered from zero through the largest address in the syntax.
These bounds are fixed by the command, independently of the input length,
loop iteration counts and execution time.
-/

namespace PNP.Pure.Tape.Cursor.ControlCode

def primitives : Cmd → Nat
  | .test _ _ => 1
  | .move _ _ => 1
  | .branch c l r => primitives c + (primitives l + primitives r)
  | .untilTrue c => primitives c

def highest : Cmd → Nat
  | .test i _ => i
  | .move i _ => i
  | .branch c l r => upper (highest c) (upper (highest l) (highest r))
  | .untilTrue c => highest c

theorem concat_length {S : Type} (xs ys : List S) :
    (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih => exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm

theorem branch_count (A L R : Block) :
    (branchBlock A L R).states.length = A.states.length + (L.states.length + R.states.length) := by
  change (branchLabels A L R).length = _
  unfold branchLabels
  rw [concat_length,concat_length,mapped_length,mapped_length,mapped_length]

theorem primitive_count (c : Cmd) : (assemble c).states.length = primitives c := by
  induction c with
  | test => rfl
  | move => rfl
  | branch c l r hc hl hr =>
    exact (branch_count (assemble c) (assemble l) (assemble r)).trans (add_eq hc (add_eq hl hr))
  | untilTrue _ ih => exact ih

theorem labels_exact (c : Cmd) :
    (control (assemble c)).states.length = primitives c + 2 :=
  (state_count _).trans (congrArg (fun n => n+2) (primitive_count c))

theorem upper_iff {i j b : Nat} : upper i j ≤ b ↔ i ≤ b ∧ j ≤ b :=
  ⟨fun h => ⟨Nat.le_trans (upper_left _ _) h,Nat.le_trans (upper_right _ _) h⟩,
   fun h => if le : i ≤ j then Nat.le_trans (Nat.le_of_eq (ite_eq_left le)) h.2
     else Nat.le_trans (Nat.le_of_eq (ite_eq_right le)) h.1⟩

theorem cap_le {S : Type} (f : S → Nat) (xs : List S) (b : Nat) (h : ∀ q, f q ≤ b) :
    cap f xs ≤ b := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x _ ih => exact upper_iff.mpr ⟨h x,ih⟩

theorem largest_iff (c : Cmd) (b : Nat) :
    (∀ q, (assemble c).key q ≤ b) ↔ highest c ≤ b := by
  induction c with
  | test => exact ⟨fun h => h (),fun h _ => h⟩
  | move => exact ⟨fun h => h (),fun h _ => h⟩
  | untilTrue _ ih => exact ih
  | branch c l r hc hl hr =>
    constructor
    · intro h
      exact upper_iff.mpr
        ⟨hc.mp (fun q => h (.inl q)),upper_iff.mpr
          ⟨hl.mp (fun q => h (.inr (.inl q))),hr.mp (fun q => h (.inr (.inr q)))⟩⟩
    · intro h
      have first := upper_iff.mp h
      have arms := upper_iff.mp first.2
      change ∀ q : Fork (assemble c) (assemble l) (assemble r), _
      exact fun q => match q with
        | .inl a => hc.mpr first.1 a
        | .inr (.inl a) => hl.mpr arms.1 a
        | .inr (.inr a) => hr.mpr arms.2 a

theorem keys_exact (c : Cmd) : (control (assemble c)).keys.length = highest c + 1 := by
  apply (key_count _).trans
  apply congrArg Nat.succ
  apply Nat.le_antisymm
  · exact cap_le _ _ _ ((largest_iff c _).mpr (Nat.le_refl _))
  · exact (largest_iff c _).mp fun q => cap_mem _ ((assemble c).covers q)


end PNP.Pure.Tape.Cursor.ControlCode

#print axioms PNP.Pure.Tape.Cursor.ControlCode.concat_length
#print axioms PNP.Pure.Tape.Cursor.ControlCode.branch_count
#print axioms PNP.Pure.Tape.Cursor.ControlCode.primitive_count
#print axioms PNP.Pure.Tape.Cursor.ControlCode.labels_exact
#print axioms PNP.Pure.Tape.Cursor.ControlCode.upper_iff
#print axioms PNP.Pure.Tape.Cursor.ControlCode.cap_le
#print axioms PNP.Pure.Tape.Cursor.ControlCode.largest_iff
#print axioms PNP.Pure.Tape.Cursor.ControlCode.keys_exact
