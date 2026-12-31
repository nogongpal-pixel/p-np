import PNP.PureTraceCone

/-!
# Forced bits inside a nonfunctional accepting tableau

A row can contain more than one symbol at a cell. Every configuration
made of marked entries must still lead to acceptance by the terminal
time. A symbol whose insertion at a marked row would cause rejection
is consequently absent from every valid positive tableau.
-/

namespace PNP.Pure.Tape.TraceBound

open PNP.Pure.Tape.Universal PNP.Pure.Tape.Universal.TableauProof

variable {Q Γ : Type} (M : Machine Q Γ)
variable {L R n k t i : Nat} {x : Word n} {z : Data} {c : Config Q Γ}

def future (c : Config Q Γ) : Nat → Config Q Γ
  | 0 => c
  | j+1 => M.step (future c j)

theorem future_head (here : c.head ≤ t) (j : Nat) : (future M c j).head ≤ t+j := by
  induction j with
  | zero => exact here
  | succ j ih =>
    let v := future M c j
    exact Nat.le_trans (advance_le v.head (M.rule v.state (v.cells v.head)).move)
      (Nat.succ_le_succ ih)

theorem future_marked (size : TableauProof.Fits M L R n)
    (program : ProgramAt z R (Index.describe M)) (valid : Tableau z L R n)
    (here : c.head ≤ t) (marked : Marked M z L t c) (j : Nat) (endBy : t+j ≤ L) :
    Marked M z L (t+j) (future M c j) := by
  induction j with
  | zero => exact marked
  | succ j ih =>
    have early := Nat.le_of_succ_le endBy
    have checks := valid.2.1 (t+j) early endBy
    exact marked_step M size program _
      (Nat.le_trans (future_head M here j) early)
      (Nat.le_trans (future_head M here (j+1)) endBy)
      (ih early) checks.1 checks.2

theorem future_accepts (size : TableauProof.Fits M L R n)
    (program : ProgramAt z R (Index.describe M)) (valid : Tableau z L R n)
    (here : c.head ≤ t) (marked : Marked M z L t c) (j : Nat) (finish : t+j = L) :
    M.accept (future M c j).state = true := by
  have mark := future_marked M size program valid here marked j (Nat.le_of_eq finish)
  have finalState : z.state L (Index.stateIndex M (future M c j).state) := finish ▸ mark.1
  have bound := state_le M size.2.2.2.1 (future M c j).state
  exact (answer M program bound).mp (valid.2.2 _ bound finalState)

def replaceCell (c : Config Q Γ) (i : Nat) (a : Γ) : Config Q Γ :=
  ⟨c.state,c.head,fun j => if j = i then a else c.cells j⟩

theorem replace_marked {a : Γ} (marked : Marked M z L t c)
    (extra : z.cell t i (Index.symbolIndex M a)) :
    Marked M z L t (replaceCell c i a) := by
  refine ⟨marked.1,marked.2.1,?_⟩
  intro j hj
  change z.cell t j (Index.symbolIndex M (if j = i then a else c.cells j))
  if eq : j = i then
    subst j
    rw [ite_eq_left rfl]
    exact extra
  else
    rw [ite_eq_right eq]
    exact marked.2.2 j hj

theorem excluded_symbol {a : Γ} (size : TableauProof.Fits M L R n)
    (program : ProgramAt z R (Index.describe M)) (valid : Tableau z L R n)
    (here : c.head ≤ t) (marked : Marked M z L t c) (j : Nat) (finish : t+j = L)
    (reject : M.accept (future M (replaceCell c i a) j).state = false) :
    ¬z.cell t i (Index.symbolIndex M a) :=
  fun extra => Bool.false_ne_true (reject.symm.trans
    (future_accepts M size program valid (c := replaceCell c i a)
      here (replace_marked M marked extra) j finish))

/-- At time t the data at even cells stores true bits as the symbol a.
For a false bit, changing just that one cell to a causes rejection. -/
def Sensitive (x : Word n) (f : Word k → Bool) (t j : Nat) (a : Γ) :=
  k < n ∧ t+j = 2^n ∧
  ∀ v : Word k,
    let row := M.after (fullInput x) t
    let col := push (value v) false
    (f v = true → row.cells col = a) ∧
    (f v = false → M.accept (future M (replaceCell row col a) j).state = false)

variable {f : Word k → Bool} {j : Nat} {a : Γ}

theorem forced_bit (size : TableauProof.Fits M (2^n) R n)
    (start : Starts (code M R) x) (sensitive : Sensitive M x f t j a)
    {T : Table} (valid : Evidence x R T) (v : Word k) :
    T 3 t (push (value v) false) (Index.symbolIndex M a) 0 0 = f v := by
  have pre := prefix_program M start T
  have early := Nat.le_trans (Nat.le_add_right t j) (Nat.le_of_eq sensitive.2.1)
  have marked := marked_after M size pre (port_source _ _ (fun _ => rfl)) valid.1 valid.2 t early
  have bit := sensitive.2.2 v
  cases h : f v with
  | false =>
    exact Bool.eq_false_iff.mpr (excluded_symbol M size pre valid.2
      (M.drift (fullInput x) t) marked j sensitive.2.1 (bit.2 h))
  | true =>
    have read := marked.2.2 _ (Nat.le_of_lt (cell_room v sensitive.1 false))
    change (ports x R T).cell t (push (value v) false)
      (Index.symbolIndex M ((M.after (fullInput x) t).cells (push (value v) false))) at read
    rw [bit.1 h] at read
    exact read

theorem forced_projection (size : TableauProof.Fits M (2^n) R n)
    (start : Starts (code M R) x) (sensitive : Sensitive M x f t j a)
    {p : Program (Pin n)} (valid : Evidence x R (decode p)) :
    ∃ q : Program (Fin k), q.size = p.size ∧ q.negs = p.negs ∧
      ∀ v : Word k, output q v = f v := by
  obtain ⟨q,cost,invs,ok⟩ := restrict_cell p k t (Index.symbolIndex M a)
  exact ⟨q,cost,invs,fun v => (ok v).trans (forced_bit M size start sensitive valid v)⟩

theorem transfer_lower {b : Nat} (size : TableauProof.Fits M (2^n) R n)
    (start : Starts (code M R) x) (sensitive : Sensitive M x f t j a)
    (lower : ∀ q : Program (Fin k), (∀ v : Word k, output q v = f v) → b < q.size) :
    Hard x R b := by
  intro p valid
  obtain ⟨q,cost,_,ok⟩ := forced_projection M size start sensitive valid
  exact Nat.lt_of_lt_of_eq (lower q ok) cost


end PNP.Pure.Tape.TraceBound

#print axioms PNP.Pure.Tape.TraceBound.future_head
#print axioms PNP.Pure.Tape.TraceBound.future_marked
#print axioms PNP.Pure.Tape.TraceBound.future_accepts
#print axioms PNP.Pure.Tape.TraceBound.replace_marked
#print axioms PNP.Pure.Tape.TraceBound.excluded_symbol
#print axioms PNP.Pure.Tape.TraceBound.forced_bit
#print axioms PNP.Pure.Tape.TraceBound.forced_projection
#print axioms PNP.Pure.Tape.TraceBound.transfer_lower
