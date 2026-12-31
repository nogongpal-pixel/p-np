import PNP.PureAntiData

/-!
# Unbounded soundness of a finite table

The tail is a summary, not a tape boundary. Both the head and every
actual cell have to be represented, even after arbitrarily many steps.
-/

namespace PNP.Pure.Tape.TraceBound.Anti

open Universal Universal.TableauProof PNP.Pure.Tape.Index

variable {Q Γ : Type} {L R n t i h : Nat} {x : Word n} {z : Data}

def viewAt (L i : Nat) := if i ≤ L then i else L

theorem inside (le : i ≤ L) : viewAt L i = i := ite_eq_left le

theorem tail (le : L ≤ i) : viewAt L i = L :=
  if h : i ≤ L then (inside h).trans (Nat.le_antisymm h le) else ite_eq_right h

theorem view_le (L i : Nat) : viewAt L i ≤ L := by
  if le : i ≤ L then
    rw [inside le]
    exact le
  else
    exact Nat.le_of_eq (ite_eq_right le)

theorem view_high (le : n ≤ L) (hi : n ≤ i) : n ≤ viewAt L i := by
  if h : i ≤ L then
    rw [inside h]
    exact hi
  else
    rw [tail (Nat.le_of_lt (Nat.lt_of_not_ge h))]
    exact le

theorem view_other (ne : i ≠ h) (L : Nat) :
    viewAt L i ≠ viewAt L h ∨ viewAt L h = L := by
  rcases Nat.lt_or_ge h L with low | high
  · left
    rw [inside (Nat.le_of_lt low)]
    if hi : i ≤ L then
      rw [inside hi]
      exact ne
    else
      rw [tail (Nat.le_of_lt (Nat.lt_of_not_ge hi))]
      exact (Nat.ne_of_lt low).symm
  · exact .inr (tail high)

theorem view_move (L h : Nat) (m : Move) :
    Motion L (viewAt L h) (direction m) (viewAt L (advance h m)) := by
  if low : h ≤ L then
    rw [inside low]
    if there : advance h m ≤ L then
      exact .inl ((move_iff m).mpr (inside there))
    else
      have high := Nat.lt_of_not_ge there
      have eq := Nat.le_antisymm low (Nat.le_of_succ_le_succ (Nat.le_trans high (advance_le h m)))
      exact .inr ⟨eq,tail (Nat.le_of_lt high)⟩
  else
    have high := Nat.lt_of_not_ge low
    have far : L ≤ advance h m := by
      cases m with
      | left => exact Nat.le_pred_of_lt high
      | stay => exact Nat.le_of_lt high
      | right => exact Nat.le_succ_of_le (Nat.le_of_lt high)
    exact .inr ⟨tail (Nat.le_of_lt high),tail far⟩

variable (M : Machine Q Γ)

def Covered (z : Data) (L t : Nat) (c : Config Q Γ) :=
  Live z t (stateIndex M c.state) (viewAt L c.head) ∧
  ∀ i, Has z t (stateIndex M c.state) (viewAt L c.head)
    (viewAt L i) (symbolIndex M (c.cells i))

theorem loaded_covered (sz : TableauProof.Fits M L R n)
    (p : ProgramAt z R (describe M)) (src : SourceAt z x)
    (ok : Seed z L R n) : Covered M z L 0 (M.load x) := by
  have qs := state_le M sz.2.2.2.1 M.start
  have atZero := ok _ qs ((start M p qs).mpr rfl)
  have zero : viewAt L (M.load x).head = 0 := inside (Nat.zero_le _)
  unfold Covered
  rw [zero]
  refine ⟨atZero.1,?_⟩
  intro i
  have bound := symbol_le M sz.2.2.2.2 ((M.load x).cells i)
  have mark := atZero.2 _ bound
  have len := Nat.le_trans (Nat.le_add_right _ _) sz.1
  rcases Nat.lt_or_ge i n with low | high
  · rw [inside (Nat.le_trans (Nat.le_of_lt low) len)]
    exact mark.1 i low ((DiagonalTime.loaded M p src low bound).mpr rfl)
  · exact mark.2 ((DiagonalTime.background M p x high bound).mpr rfl)
      _ (view_le L i) (view_high len high)

theorem actual_link (sz : TableauProof.Fits M L R n)
    (p : ProgramAt z R (describe M)) (ok : Closed z L R n)
    (c : Config Q Γ) (ht : t ≤ L) (here : Covered M z L t c) :
    let d := M.rule c.state (c.cells c.head)
    Link z L R t (stateIndex M c.state) (viewAt L c.head) (symbolIndex M (c.cells c.head))
      (stateIndex M d.next) (symbolIndex M d.write) (direction d.move) := by
  let d := M.rule c.state (c.cells c.head)
  have hq := state_le M sz.2.2.2.1 c.state
  have ha := symbol_le M sz.2.2.2.2 (c.cells c.head)
  have hu := state_le M sz.2.2.2.1 d.next
  have hb := symbol_le M sz.2.2.2.2 d.write
  have hw := Nat.le_trans (direction_bound d.move) sz.2.1
  exact ok.2 _ ht _ hq _ (view_le _ _) here.1 _ ha (here.2 c.head) _ hu _ hb _ hw
    ((rule M p hq ha hu hb hw).mpr ⟨rfl,rfl,rfl⟩)

theorem successor_covered (sz : TableauProof.Fits M L R n)
    (p : ProgramAt z R (describe M)) (ok : Closed z L R n)
    (c : Config Q Γ) (ht : t ≤ L) (here : Covered M z L t c) :
    ∃ k, k ≤ L ∧ Covered M z L k (M.step c) := by
  let d := M.rule c.state (c.cells c.head)
  have go := (actual_link M sz p ok c ht here).2
  obtain ⟨k,hk,nxt,write,keep⟩ := go _ (view_le L (advance c.head d.move))
    (view_move L c.head d.move)
  refine ⟨k,hk,nxt,?_⟩
  intro i
  if eq : i = c.head then
    subst i
    rw [changed M c]
    exact write
  else
    rw [untouched M c eq]
    exact keep _ (view_le _ _) (view_other eq L)
      _ (symbol_le M sz.2.2.2.2 (c.cells i)) (here.2 i)

theorem all_covered (sz : TableauProof.Fits M L R n)
    (p : ProgramAt z R (describe M)) (src : SourceAt z x)
    (ok : Closed z L R n) (time : Nat) :
    ∃ k, k ≤ L ∧ Covered M z L k (M.after x time) := by
  induction time with
  | zero => exact ⟨0,Nat.zero_le _,loaded_covered M sz p src ok.1⟩
  | succ time ih =>
    obtain ⟨k,hk,here⟩ := ih
    exact successor_covered M sz p ok _ hk here

theorem sound (sz : TableauProof.Fits M L R n)
    (p : ProgramAt z R (describe M)) (src : SourceAt z x)
    (ok : Closed z L R n) (stop : M.halted (M.after x t).state = true) :
    M.result x t ≠ true := by
  obtain ⟨k,hk,here⟩ := all_covered M sz p src ok t
  let c := M.after x t
  have safe := (actual_link M sz p ok c hk here).1
  rw [M.absorbing c.state stop (c.cells c.head)] at safe
  exact fun yes => safe rfl rfl rfl ((answer M p (state_le M sz.2.2.2.1 c.state)).mpr yes)

end PNP.Pure.Tape.TraceBound.Anti

#print axioms PNP.Pure.Tape.TraceBound.Anti.inside
#print axioms PNP.Pure.Tape.TraceBound.Anti.tail
#print axioms PNP.Pure.Tape.TraceBound.Anti.view_le
#print axioms PNP.Pure.Tape.TraceBound.Anti.view_high
#print axioms PNP.Pure.Tape.TraceBound.Anti.view_other
#print axioms PNP.Pure.Tape.TraceBound.Anti.view_move
#print axioms PNP.Pure.Tape.TraceBound.Anti.loaded_covered
#print axioms PNP.Pure.Tape.TraceBound.Anti.actual_link
#print axioms PNP.Pure.Tape.TraceBound.Anti.successor_covered
#print axioms PNP.Pure.Tape.TraceBound.Anti.all_covered
#print axioms PNP.Pure.Tape.TraceBound.Anti.sound
