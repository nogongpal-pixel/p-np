import PNP.PureLiftFront

/-!
# Removing the trailing triple and dispatching on the left tag
-/

namespace PNP.Pure.Tape.Lift

variable {Q Γ : Type} (M : Machine Q Γ)
variable {a : Nat → Cell Γ} {u : Stream} {l r : Nat} {f : Nat → Kind}

theorem pop1 (t : Tag) (h : Zone u a l (r+1) f) (live : l ≤ r) :
    Goes (machine M) (.popOne t) r a (.popTwo t) r.pred (repaint a r .blank) 1 :=
  Goes.tick (d := .left) (by_kind M (h.active r live (Nat.lt_succ_self _)) rfl)

theorem pop2 (t : Tag) (h : Zone u a l (r+1) f) (live : l ≤ r) :
    Goes (machine M) (.popTwo t) r a (.popThree t) r.pred (repaint a r .blank) 1 :=
  Goes.tick (d := .left) (by_kind M (h.active r live (Nat.lt_succ_self _)) rfl)

theorem pop3 (t : Tag) (h : Zone u a l (r+1) f) (live : l ≤ r) :
    Goes (machine M) (.popThree t) r a (dispatch t (u r)) r.pred (repaint a r .blank) 1 :=
  Goes.tick (d := .left) (by_kind M (h.active r live (Nat.lt_succ_self _)) rfl)

theorem pop_three (t : Tag) (h : Zone u a l (r+3) f) (le : l ≤ r) :
    ∃ b, Goes (machine M) (.popOne t) (r+2) a (dispatch t (u r)) r.pred b 3 ∧
      Zone u b l r f ∧ Preserves a b := by
  have z₁ := h.pop (Nat.le_succ_of_le (Nat.le_succ_of_le le))
  have z₂ := z₁.pop (Nat.le_succ_of_le le)
  have z₃ := z₂.pop le
  have first := pop1 M t h (Nat.le_succ_of_le (Nat.le_succ_of_le le))
  exact ⟨_, (first.follow (pop2 M _ z₁ (Nat.le_succ_of_le le))).follow (pop3 M _ z₂ le),
    z₃, (painted _ _ _).chain ((painted _ _ _).chain (painted _ _ _))⟩

def scanTime (r : Nat) := 3+(r+1)+3

theorem scan_pair (h : Zone u a l (r+3) clearFace) (le : l+3 ≤ r) :
    ∃ b, Goes (machine M) .read l a (dispatch (tag u l) (u r)) r.pred b (scanTime (r+3)) ∧
      Zone u b (l+3) r (flag l) ∧ Preserves a b := by
  obtain ⟨b, first, kept, same⟩ := read_seek M h (Nat.le_trans le (Nat.le_add_right _ _))
  obtain ⟨c, rest, last, eq⟩ := pop_three M (tag u l) kept le
  exact ⟨c, first.follow rest, last, same.chain eq⟩

theorem rewind (v : Bool) (h : Zone u a (l+3) r (flag l)) (le : l+3 ≤ r) :
    Goes (machine M) (.returning v) r.pred a (.returning v) l a r.pred := by
  have between : l < r :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)) le
  refine Goes.left _ _ _ (Nat.le_pred_of_lt between) ?_
  intro j gt bound
  have limit : j < r := Nat.lt_of_le_of_lt bound (Nat.pred_lt_self
    (Nat.lt_of_le_of_lt (Nat.zero_le _) between))
  have read : ∀ (z : Cell Γ), z.2.1 ≠ .mark →
      (machine M).rule (.returning v) z = ⟨.returning v, z, .left⟩ := by
    intro z ne
    obtain ⟨x,k,y⟩ := z
    cases k with
    | blank | raw _ => rfl
    | mark => exact False.elim (ne rfl)
  apply read
  intro atMark
  rcases Nat.lt_or_ge j (l+3) with past | active
  · exact Kind.noConfusion (atMark.symm.trans ((h.past j past).trans (flag_after gt)))
  · exact Kind.noConfusion (atMark.symm.trans (h.active j active limit))

def writeBit (a : Nat → Cell Γ) (l : Nat) (v : Bool) :=
  put a l ((a l).1, Kind.blank, M.code v)

theorem store_bit (v : Bool) (h : Zone u a (l+3) r (flag l)) :
    Goes (machine M) (.returning v) l a .read (l+3) (writeBit M a l v) 3 := by
  have mark : (a l).2.1 = .mark :=
    (h.past l (Nat.lt_add_of_pos_right (Nat.zero_lt_succ _))).trans (ite_eq_left rfl)
  have one : Goes (machine M) (.returning v) l a .skipOne (l+1) (writeBit M a l v) 1 :=
    Goes.tick (d := .right) (by_kind M mark rfl)
  have two : Goes (machine M) .skipOne (l+1) (writeBit M a l v)
      .skipTwo (l+2) (writeBit M a l v) 1 := Goes.pass (d := .right) rfl
  exact (one.follow two).follow (Goes.pass (d := .right) rfl)

theorem restored (v : Bool) (h : Zone u a (l+3) r (flag l)) (le : l+3 ≤ r) :
    Zone u (writeBit M a l v) (l+3) r clearFace := by
  have diff : ∀ j, j ≠ l → (writeBit M a l v j).2.1 = (a j).2.1 :=
    fun _ ne => congrArg (fun z : Cell Γ => z.2.1) (put_away _ _ ne)
  have before : l < l+3 := Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)
  constructor
  · intro j lt
    by_cases here : j = l
    · subst j
      have eq : writeBit M a l v l = ((a l).1, Kind.blank, M.code v) := put_here _ _ _
      have clear := congrArg (fun z : Cell Γ => z.2.1) eq
      exact clear
    · exact (diff j here).trans ((h.past j lt).trans (ite_eq_right here))
  · intro j left right
    exact (diff j (Nat.ne_of_gt (Nat.lt_of_lt_of_le before left))).trans (h.active j left right)
  · intro j beyond
    exact (diff j (Nat.ne_of_gt (Nat.lt_of_lt_of_le before (Nat.le_trans le beyond)))).trans
      (h.beyond j beyond)

end PNP.Pure.Tape.Lift

#print axioms PNP.Pure.Tape.Lift.scan_pair
#print axioms PNP.Pure.Tape.Lift.rewind
#print axioms PNP.Pure.Tape.Lift.store_bit
#print axioms PNP.Pure.Tape.Lift.restored
