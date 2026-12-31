import PNP.PureTableauRecord

/-!
# The recorded run satisfies every bounded check

A marked triple is the actual state, head and scanned symbol. The
program then identifies the unique transition. No assumption on
non-addressed parts of the data or on halting is used.
-/

namespace PNP.Pure.Tape.Universal.TableauProof

open PNP.Pure.Tape.Index

variable {Q Γ : Type} (M : Machine Q Γ)
variable {L R n t : Nat} {x y : Word n} {z : Data}

theorem recorded_act (lim : R ≤ L) (p : ProgramAt z R (describe M))
    (wr : Written z L (record M x y)) (ht : t < L) : Act z L R t := by
  intro h hh head q hq state a ha cell u hu b hb w hw read
  have now := Nat.le_of_lt ht
  have atHead := (recorded_head M wr now hh).mp head
  have atState := (recorded_state M wr now (Nat.le_trans hq lim)).mp state
  have atCell := (recorded_cell M wr now hh (Nat.le_trans ha lim)).mp cell
  subst h q a
  let c := M.after (append x y) t
  let r := M.rule c.state (c.cells c.head)
  have fields := (rule M p hq ha hu hb hw).mp read
  refine ⟨(recorded_state M wr ht (Nat.le_trans hu lim)).mpr fields.1,
    (recorded_cell M wr ht hh (Nat.le_trans hb lim)).mpr
      (fields.2.1.trans (congrArg (symbolIndex M) (changed M c)).symm),?_⟩
  intro j hj move
  rw [fields.2.2] at move
  exact (recorded_head M wr ht hj).mpr ((move_iff r.move).mp move)

theorem recorded_keep (lim : R ≤ L) (wr : Written z L (record M x y)) (ht : t < L) :
    Keep z L R t := by
  intro h hh head i hi ne a ha old
  have now := Nat.le_of_lt ht
  have hL := Nat.le_trans ha lim
  have atHead := (recorded_head M wr now hh).mp head
  have atCell := (recorded_cell M wr now hi hL).mp old
  subst h
  have saved := untouched M (M.after (append x y) t) ne
  exact (recorded_cell M wr ht hi hL).mpr (atCell.trans (congrArg (symbolIndex M) saved).symm)

theorem recorded_final (lim : R ≤ L) (p : ProgramAt z R (describe M))
    (wr : Written z L (record M x y)) (yes : M.result (append x y) L = true) :
    Final z L R := by
  intro q hq state
  have atState := (recorded_state M wr (Nat.le_refl _) (Nat.le_trans hq lim)).mp state
  subst q
  exact (answer M p hq).mpr yes

theorem recorded (size : Fits M L R n) (p : ProgramAt z R (describe M))
    (src : SourceAt z x) (wr : Written z L (record M x y))
    (yes : M.result (append x y) L = true) : Tableau z L R n :=
  ⟨recorded_initial M size p src wr, fun _ _ ht =>
      ⟨recorded_act M size.2.2.1 p wr ht,recorded_keep M size.2.2.1 wr ht⟩,
    recorded_final M size.2.2.1 p wr yes⟩

end PNP.Pure.Tape.Universal.TableauProof

#print axioms PNP.Pure.Tape.Universal.TableauProof.recorded_act
#print axioms PNP.Pure.Tape.Universal.TableauProof.recorded_keep
#print axioms PNP.Pure.Tape.Universal.TableauProof.recorded_final
#print axioms PNP.Pure.Tape.Universal.TableauProof.recorded
