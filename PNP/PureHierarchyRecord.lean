import PNP.PureHierarchySound

/-!
# Exact records for plain inputs
-/

namespace PNP.Pure.Tape.DiagonalTime

open Universal Universal.TableauProof PNP.Pure.Tape.Index

variable {Q Γ : Type} (M : Machine Q Γ)
variable {L R n t i q a h : Nat} {x : Word n} {z : Data}

def plain (x : Word n) : Table :=
  fun tag t u v _ _ =>
    let c := M.after x t
    match tag with
    | 0 => false
    | 1 => u == stateIndex M c.state
    | 2 => u == c.head
    | 3 => v == symbolIndex M (c.cells u)
    | _ => false

theorem exact_state (wr : Written z L (plain M x)) (ht : t ≤ L) (hq : q ≤ L) :
    z.state t q ↔ q = stateIndex M (M.after x t).state :=
  (bit_congr (wr 1 t q 0 0 0 (by decide) ht hq
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))).trans TableauProof.number

theorem exact_head (wr : Written z L (plain M x)) (ht : t ≤ L) (hh : h ≤ L) :
    z.head t h ↔ h = (M.after x t).head :=
  (bit_congr (wr 2 t h 0 0 0 (by decide) ht hh
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))).trans TableauProof.number

theorem exact_cell (wr : Written z L (plain M x))
    (ht : t ≤ L) (hi : i ≤ L) (ha : a ≤ L) :
    z.cell t i a ↔ a = symbolIndex M ((M.after x t).cells i) :=
  (bit_congr (wr 3 t i a 0 0 (by decide) ht hi ha
    (Nat.zero_le _) (Nat.zero_le _))).trans TableauProof.number

theorem exact_initial (size : TableauProof.Fits M L R n) (p : ProgramAt z R (describe M))
    (src : SourceAt z x) (wr : Written z L (plain M x)) :
    Begin z L R n := by
  have zero := Nat.zero_le L
  refine ⟨(exact_head M wr zero zero).mpr rfl,?_,?_⟩
  · intro q hq first
    exact (exact_state M wr zero (Nat.le_trans hq size.2.2.1)).mpr ((start M p hq).mp first)
  · intro a ha
    have hL := Nat.le_trans ha size.2.2.1
    constructor
    · intro i hi
      have inside := Nat.le_trans (Nat.le_of_lt (Nat.lt_add_right n hi)) size.1
      exact fun bit => (exact_cell M wr zero inside hL).mpr ((loaded M p src hi ha).mp bit)
    · intro empty i hi tail
      exact (exact_cell M wr zero hi hL).mpr ((background M p x tail ha).mp empty)

theorem exact_act (lim : R ≤ L) (p : ProgramAt z R (describe M))
    (wr : Written z L (plain M x)) (ht : t < L) : Act z L R t := by
  intro h hh head q hq state a ha cell u hu b hb w hw read
  have now := Nat.le_of_lt ht
  have atHead := (exact_head M wr now hh).mp head
  have atState := (exact_state M wr now (Nat.le_trans hq lim)).mp state
  have atCell := (exact_cell M wr now hh (Nat.le_trans ha lim)).mp cell
  subst h q a
  let c := M.after x t
  let r := M.rule c.state (c.cells c.head)
  have fields := (rule M p hq ha hu hb hw).mp read
  refine ⟨(exact_state M wr ht (Nat.le_trans hu lim)).mpr fields.1,
    (exact_cell M wr ht hh (Nat.le_trans hb lim)).mpr
      (fields.2.1.trans (congrArg (symbolIndex M) (changed M c)).symm),?_⟩
  intro j hj move
  rw [fields.2.2] at move
  exact (exact_head M wr ht hj).mpr ((move_iff r.move).mp move)

theorem exact_keep (lim : R ≤ L) (wr : Written z L (plain M x)) (ht : t < L) :
    Keep z L R t := by
  intro h hh head i hi ne a ha old
  have now := Nat.le_of_lt ht
  have hL := Nat.le_trans ha lim
  have atHead := (exact_head M wr now hh).mp head
  have atCell := (exact_cell M wr now hi hL).mp old
  subst h
  have saved := untouched M (M.after x t) ne
  exact (exact_cell M wr ht hi hL).mpr (atCell.trans (congrArg (symbolIndex M) saved).symm)

theorem exact_final (lim : R ≤ L) (p : ProgramAt z R (describe M))
    (wr : Written z L (plain M x)) (yes : M.result x L = true) :
    Final z L R := by
  intro q hq state
  have atState := (exact_state M wr (Nat.le_refl _) (Nat.le_trans hq lim)).mp state
  subst q
  exact (answer M p hq).mpr yes

theorem complete (size : TableauProof.Fits M L R n) (p : ProgramAt z R (describe M))
    (src : SourceAt z x) (wr : Written z L (plain M x))
    (yes : M.result x L = true) : Run z L R n :=
  ⟨exact_initial M size p src wr, fun _ _ ht =>
      ⟨exact_act M size.2.2.1 p wr ht,exact_keep M size.2.2.1 wr ht⟩,
    exact_final M size.2.2.1 p wr yes⟩

end PNP.Pure.Tape.DiagonalTime

#print axioms PNP.Pure.Tape.DiagonalTime.exact_state
#print axioms PNP.Pure.Tape.DiagonalTime.exact_head
#print axioms PNP.Pure.Tape.DiagonalTime.exact_cell
#print axioms PNP.Pure.Tape.DiagonalTime.exact_initial
#print axioms PNP.Pure.Tape.DiagonalTime.exact_act
#print axioms PNP.Pure.Tape.DiagonalTime.exact_keep
#print axioms PNP.Pure.Tape.DiagonalTime.exact_final
#print axioms PNP.Pure.Tape.DiagonalTime.complete
