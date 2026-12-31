import PNP.PureTableauCells

/-!
# A table of the actual run

The table is defined before the external data z is chosen. Each
readout lemma uses Written only inside its stated coordinate bounds.
-/

namespace PNP.Pure.Tape.Universal.TableauProof

open PNP.Pure.Tape.Index

variable {Q Γ : Type} (M : Machine Q Γ)
variable {L R n t i q a h : Nat} {x y : Word n} {z : Data}

def record (x y : Word n) : Table :=
  fun tag t u v _ _ =>
    let c := M.after (append x y) t
    match tag with
    | 0 => Lift.stream y t
    | 1 => u == stateIndex M c.state
    | 2 => u == c.head
    | 3 => v == symbolIndex M (c.cells u)
    | _ => false

theorem recorded_guess (len : n+n ≤ L) (wr : Written z L (record M x y)) :
    GuessAt z y :=
  fun i hi =>
    have hL := Nat.le_trans (Nat.le_of_lt (Nat.lt_add_right n hi)) len
    wr 0 i 0 0 0 0 (by decide) hL (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _)

theorem recorded_state (wr : Written z L (record M x y)) (ht : t ≤ L) (hq : q ≤ L) :
    z.state t q ↔ q = stateIndex M (M.after (append x y) t).state :=
  (bit_congr (wr 1 t q 0 0 0 (by decide) ht hq
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))).trans number

theorem recorded_head (wr : Written z L (record M x y)) (ht : t ≤ L) (hh : h ≤ L) :
    z.head t h ↔ h = (M.after (append x y) t).head :=
  (bit_congr (wr 2 t h 0 0 0 (by decide) ht hh
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))).trans number

theorem recorded_cell (wr : Written z L (record M x y))
    (ht : t ≤ L) (hi : i ≤ L) (ha : a ≤ L) :
    z.cell t i a ↔ a = symbolIndex M ((M.after (append x y) t).cells i) :=
  (bit_congr (wr 3 t i a 0 0 (by decide) ht hi ha
    (Nat.zero_le _) (Nat.zero_le _))).trans number

theorem recorded_initial (size : Fits M L R n) (p : ProgramAt z R (describe M))
    (src : SourceAt z x) (wr : Written z L (record M x y)) :
    Initial z L R n := by
  have zero := Nat.zero_le L
  have guess := recorded_guess M size.1 wr
  refine ⟨(recorded_head M wr zero zero).mpr rfl,?_,?_⟩
  · intro q hq first
    exact (recorded_state M wr zero (Nat.le_trans hq size.2.2.1)).mpr ((start M p hq).mp first)
  · intro a ha
    have hL := Nat.le_trans ha size.2.2.1
    constructor
    · intro i _ hi
      have left := Nat.le_trans (Nat.le_of_lt (Nat.lt_add_right n hi)) size.1
      have right := Nat.le_trans (Nat.le_of_lt (Nat.add_lt_add_left hi n)) size.1
      exact ⟨fun bit => (recorded_cell M wr zero left hL).mpr ((input_cell M p src y hi ha).mp bit),
        fun bit => (recorded_cell M wr zero right hL).mpr ((guess_cell M p x guess hi ha).mp bit)⟩
    · intro empty i hi tail
      exact (recorded_cell M wr zero hi hL).mpr ((blank_cell M p x y tail ha).mp empty)

end PNP.Pure.Tape.Universal.TableauProof

#print axioms PNP.Pure.Tape.Universal.TableauProof.recorded_guess
#print axioms PNP.Pure.Tape.Universal.TableauProof.recorded_state
#print axioms PNP.Pure.Tape.Universal.TableauProof.recorded_head
#print axioms PNP.Pure.Tape.Universal.TableauProof.recorded_cell
#print axioms PNP.Pure.Tape.Universal.TableauProof.recorded_initial
