import PNP.PureLiftZone

/-!
# Reading the left triple and finding the far end
-/

namespace PNP.Pure.Tape.Lift

variable {Q Γ : Type} (M : Machine Q Γ)
variable {a : Nat → Cell Γ} {u : Stream} {l r : Nat} {f : Nat → Kind}

/-- Expose a known readable symbol without changing any other track. -/
theorem by_kind {q : State Q} {z : Cell Γ} {k : Kind} {d : Instruction (State Q) (Cell Γ)}
    (h : z.2.1 = k) (eq : rule M q (paint z k) = d) : (machine M).rule q z = d :=
  (congrArg (rule M q) (congrArg (paint z) h)).trans eq

def tag (u : Stream) (j : Nat) : Tag := (u j, u (j+1), u (j+2))

theorem first (h : Zone u a l r clearFace) (live : l < r) :
    Goes (machine M) .read l a (.second (u l)) (l+1) (repaint a l .mark) 1 :=
  Goes.tick (d := .right) (by_kind M (h.active l (Nat.le_refl _) live) rfl)

theorem second (x : Bool) (h : Zone u a l r f) (live : l < r) :
    Goes (machine M) (.second x) l a (.third x (u l)) (l+1) (repaint a l .blank) 1 :=
  Goes.tick (d := .right) (by_kind M (h.active l (Nat.le_refl _) live) rfl)

theorem third (x y : Bool) (h : Zone u a l r f) (live : l < r) :
    Goes (machine M) (.third x y) l a (.seek (x,y,u l)) (l+1) (repaint a l .blank) 1 :=
  Goes.tick (d := .right) (by_kind M (h.active l (Nat.le_refl _) live) rfl)

theorem flag_after {j : Nat} (h : l < j) : flag l j = .blank :=
  ite_eq_right (Nat.ne_of_gt h)

theorem read_three (h : Zone u a l r clearFace) (live : l+3 ≤ r) :
    ∃ b, Goes (machine M) .read l a (.seek (tag u l)) (l+3) b 3 ∧
      Zone u b (l+3) r (flag l) ∧ Preserves a b := by
  have h₂ := Nat.le_of_succ_le live
  have h₁ := Nat.le_of_succ_le h₂
  have z₁ := h.mark.consume h₁ (k := .mark) (ite_eq_left rfl)
  have z₂ := z₁.consume h₂ (flag_after (Nat.lt_succ_self _))
  have z₃ := z₂.consume live (flag_after (Nat.lt_succ_of_lt (Nat.lt_succ_self _)))
  exact ⟨_, ((first M h h₁).follow (second M _ z₁ h₂)).follow (third M _ _ z₂ live),
    z₃, (painted _ _ _).chain ((painted _ _ _).chain (painted _ _ _))⟩

theorem at_raw (t : Tag) (v : Cell Γ) (b : Bool) (eq : v.2.1 = .raw b) :
    (machine M).rule (.seek t) v = ⟨.seek t, v, .right⟩ := by
  obtain ⟨x,y,z⟩ := v
  change y = .raw b at eq
  subst y
  rfl

theorem at_end (t : Tag) (v : Cell Γ) (eq : v.2.1 = .blank) :
    (machine M).rule (.seek t) v = ⟨.popOne t, v, .left⟩ := by
  obtain ⟨x,y,z⟩ := v
  change y = .blank at eq
  subst y
  rfl

theorem seek (t : Tag) (h : Zone u a l r f) (le : l ≤ r) :
    Goes (machine M) (.seek t) l a (.popOne t) r.pred a (r+1) :=
  have run := Goes.right (machine M) (.seek t) a le
    (fun j lo hi => at_raw M t _ _ (h.active j lo hi))
  run.follow (Goes.pass (at_end M t _ (h.beyond r (Nat.le_refl _))))

theorem read_seek (h : Zone u a l r clearFace) (live : l+3 ≤ r) :
    ∃ b, Goes (machine M) .read l a (.popOne (tag u l)) r.pred b (3+(r+1)) ∧
      Zone u b (l+3) r (flag l) ∧ Preserves a b :=
  (read_three M h live).elim fun b step =>
    ⟨b, step.1.follow (seek M _ step.2.1 live), step.2⟩

end PNP.Pure.Tape.Lift

#print axioms PNP.Pure.Tape.Lift.read_three
#print axioms PNP.Pure.Tape.Lift.read_seek
