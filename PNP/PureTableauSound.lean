import PNP.PureTableauCells

/-!
# Every positive tableau contains the actual run

Extra marks need never be ruled out. At time t the actual head is at
most t, so every required update lies inside the L window. The last
slice must accept every marked state, in particular the actual one.
-/

namespace PNP.Pure.Tape.Universal.TableauProof

open PNP.Pure.Tape.Index

variable {Q Γ : Type} (M : Machine Q Γ)
variable {L R n t : Nat} {x y : Word n} {z : Data}

def Marked (z : Data) (L t : Nat) (c : Config Q Γ) :=
  z.state t (stateIndex M c.state) ∧ z.head t c.head ∧
    All L (fun i => z.cell t i (symbolIndex M (c.cells i)))

theorem marked_load (size : Fits M L R n) (p : ProgramAt z R (describe M))
    (src : SourceAt z x) (guess : GuessAt z y) (init : Initial z L R n) :
    Marked M z L 0 (M.load (append x y)) := by
  have first := state_le M size.2.2.2.1 M.start
  refine ⟨init.2.1 _ first ((start M p first).mpr rfl),init.1,?_⟩
  intro i hL
  let c := M.load (append x y)
  have inside := symbol_le M size.2.2.2.2 (c.cells i)
  have read := init.2.2 _ inside
  rcases Nat.lt_or_ge i n with left | rest
  · exact (read.1 i (Nat.le_of_lt left) left).1 ((input_cell M p src y left inside).mpr rfl)
  rcases Nat.lt_or_ge i (n+n) with right | tail
  · obtain ⟨j,eq⟩ := difference rest
    subst i
    have hj := Nat.lt_of_add_lt_add_left right
    exact (read.1 j (Nat.le_of_lt hj) hj).2 ((guess_cell M p x guess hj inside).mpr rfl)
  · exact read.2 ((blank_cell M p x y tail inside).mpr rfl) i hL tail

theorem marked_step (size : Fits M L R n) (p : ProgramAt z R (describe M))
    (c : Config Q Γ) (here : c.head ≤ L) (there : (M.step c).head ≤ L)
    (mark : Marked M z L t c) (act : Act z L R t) (keep : Keep z L R t) :
    Marked M z L (t+1) (M.step c) := by
  let r := M.rule c.state (c.cells c.head)
  have hq := state_le M size.2.2.2.1 c.state
  have ha := symbol_le M size.2.2.2.2 (c.cells c.head)
  have hu := state_le M size.2.2.2.1 r.next
  have hb := symbol_le M size.2.2.2.2 r.write
  have hw := Nat.le_trans (direction_bound r.move) size.2.1
  have step := act c.head here mark.2.1 _ hq mark.1 _ ha (mark.2.2 _ here)
    _ hu _ hb _ hw ((rule M p hq ha hu hb hw).mpr ⟨rfl,rfl,rfl⟩)
  refine ⟨step.1,step.2.2 _ there ((move_iff r.move).mpr rfl),?_⟩
  intro i hi
  match Nat.decEq i c.head with
  | .isTrue eq =>
    rw [eq, changed M c]
    exact step.2.1
  | .isFalse ne =>
    rw [untouched M c ne]
    exact keep _ here mark.2.1 i hi ne _ (symbol_le M size.2.2.2.2 _) (mark.2.2 i hi)

theorem marked_after (size : Fits M L R n) (p : ProgramAt z R (describe M))
    (src : SourceAt z x) (guess : GuessAt z y) (table : Tableau z L R n) :
    ∀ t, t ≤ L → Marked M z L t (M.after (append x y) t)
  | 0, _ => marked_load M size p src guess table.1
  | t+1, le =>
    have prev := Nat.le_of_succ_le le
    have rules := table.2.1 t prev le
    have here := Nat.le_trans (M.drift (append x y) t) prev
    have there := Nat.le_trans (M.drift (append x y) (t+1)) le
    marked_step M size p _ here there
      (marked_after size p src guess table t prev) rules.1 rules.2

theorem accepted (size : Fits M L R n) (p : ProgramAt z R (describe M))
    (src : SourceAt z x) (guess : GuessAt z y) (table : Tableau z L R n) :
    M.result (append x y) L = true :=
  have marked := marked_after M size p src guess table L (Nat.le_refl _)
  have bound := state_le M size.2.2.2.1 (M.after (append x y) L).state
  (answer M p bound).mp (table.2.2 _ bound marked.1)

end PNP.Pure.Tape.Universal.TableauProof

#print axioms PNP.Pure.Tape.Universal.TableauProof.marked_load
#print axioms PNP.Pure.Tape.Universal.TableauProof.marked_step
#print axioms PNP.Pure.Tape.Universal.TableauProof.marked_after
#print axioms PNP.Pure.Tape.Universal.TableauProof.accepted
