import PNP.PureLiftRear

/-!
# Rejection of an incomplete next pair

The tag has no effect until the machine has found all six cells.
One or two remaining bits end on the forward read. Three to five
end at a cleared slot on the return scan.
-/

namespace PNP.Pure.Tape.Lift

variable {Q Γ : Type} (M : Machine Q Γ)
variable {a : Nat → Cell Γ} {u : Stream} {l r : Nat}

def Rejects (a : Nat → Cell Γ) (l r : Nat) :=
  ∃ j b, Goes (machine M) .read l a (.answer false) j b (scanTime r)

theorem badSecond (x : Bool) (b : Cell Γ) (h : b.2.1 = .blank) :
    (machine M).rule (.second x) b = ⟨.answer false, b, .stay⟩ := by
  obtain ⟨i,k,v⟩ := b
  change k = .blank at h
  subst k
  rfl

theorem badThird (x y : Bool) (b : Cell Γ) (h : b.2.1 = .blank) :
    (machine M).rule (.third x y) b = ⟨.answer false, b, .stay⟩ := by
  obtain ⟨i,k,v⟩ := b
  change k = .blank at h
  subst k
  rfl

theorem min_scan (r : Nat) : 3 ≤ scanTime r :=
  Nat.le_trans (Nat.le_add_right 3 _) (Nat.le_add_right _ _)

theorem reject_one (h : Zone u a l (l+1) clearFace) : Rejects M a l (l+1) := by
  have next := h.mark.consume (Nat.le_refl _) (k := .mark) (ite_eq_left rfl)
  have path := (first M h (Nat.le_refl _)).follow
    (Goes.pass (badSecond M _ _ (next.beyond _ (Nat.le_refl _))))
  exact ⟨_, _, path.weaken (Nat.le_trans (Nat.le_succ _) (min_scan _))⟩

theorem reject_two (h : Zone u a l (l+2) clearFace) : Rejects M a l (l+2) := by
  have h₁ := h.mark.consume (Nat.le_succ _) (k := .mark) (ite_eq_left rfl)
  have h₂ := h₁.consume (Nat.le_refl _) (flag_after (Nat.lt_succ_self _))
  have path := ((first M h (Nat.le_succ _)).follow (second M _ h₁ (Nat.le_refl _))).follow
    (Goes.pass (badThird M _ _ _ (h₂.beyond _ (Nat.le_refl _))))
  exact ⟨_, _, path.weaken (min_scan _)⟩

theorem gone (h : Zone u a (l+3) r (flag l)) : (a (l+2)).2.1 = .blank :=
  (h.past _ (Nat.lt_succ_self _)).trans (flag_after (Nat.lt_succ_of_lt (Nat.lt_succ_self _)))

theorem missing_pop (t : Tag) (z : Cell Γ) (h : z.2.1 = .blank) :
    (machine M).rule (.popOne t) z = ⟨.answer false, z, .stay⟩ ∧
    (machine M).rule (.popTwo t) z = ⟨.answer false, z, .stay⟩ ∧
    (machine M).rule (.popThree t) z = ⟨.answer false, z, .stay⟩ := by
  obtain ⟨i,k,v⟩ := z
  change k = .blank at h
  subst k
  exact ⟨rfl, rfl, rfl⟩

theorem reject_three (h : Zone u a l (l+3) clearFace) : Rejects M a l (l+3) := by
  obtain ⟨b, past, here, _⟩ := read_seek M h (Nat.le_refl _)
  have path := past.follow (Goes.pass (i := l+2) (missing_pop M _ _ (gone here)).1)
  exact ⟨_, _, path.weaken (Nat.add_le_add_left (Nat.le_succ_of_le (Nat.le_succ _)) _)⟩

theorem reject_four (h : Zone u a l (l+4) clearFace) : Rejects M a l (l+4) := by
  obtain ⟨b, past, here, _⟩ := read_seek M h (Nat.le_succ _)
  have path := past.follow (pop1 M _ here (Nat.le_refl _))
  have blank := gone (here.pop (Nat.le_refl _))
  exact ⟨_, _, (path.follow (Goes.pass (i := l+2) (missing_pop M _ _ blank).2.1)).weaken
    (Nat.le_succ _)⟩

theorem reject_five (h : Zone u a l (l+5) clearFace) : Rejects M a l (l+5) := by
  obtain ⟨b, past, here, _⟩ := read_seek M h (Nat.le_succ_of_le (Nat.le_succ _))
  have h₁ := here.pop (Nat.le_succ _)
  have path := (past.follow (pop1 M _ here (Nat.le_succ _))).follow
    (pop2 M _ h₁ (Nat.le_refl _))
  have blank := gone (h₁.pop (Nat.le_refl _))
  exact ⟨_, _, path.follow (Goes.pass (i := l+2) (missing_pop M _ _ blank).2.2)⟩

theorem short_tail {d : Nat} (h : Zone u a l (l+d) clearFace) (pos : 0 < d) (lt : d < 6) :
    Rejects M a l (l+d) :=
  match d with
  | 0 => False.elim (Nat.lt_irrefl 0 pos)
  | 1 => reject_one M h
  | 2 => reject_two M h
  | 3 => reject_three M h
  | 4 => reject_four M h
  | 5 => reject_five M h
  | v+6 => False.elim (Nat.not_le_of_lt lt (Nat.le_add_left 6 v))

end PNP.Pure.Tape.Lift

#print axioms PNP.Pure.Tape.Lift.short_tail
