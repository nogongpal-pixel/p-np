import PNP.PureUniversalTable
import PNP.PureRosterAddresses

/-!
# The program coordinates used in a tableau

All tests are pointwise. At an actual state and scanned symbol the
program fixes exactly one triple of transition fields. No assumption
on the unused coordinates or on injectivity of a certificate is needed.
-/

namespace PNP.Pure.Tape.Universal.TableauProof

open PNP.Pure.Tape.Index

variable {Q Γ : Type} {L R n i t q a u b w h j : Nat} {z : Data}

theorem same_number : ∀ i : Nat, (i == i) = true
  | 0 => rfl
  | i+1 => same_number i

theorem number {i j : Nat} : (i == j) = true ↔ i = j :=
  ⟨Nat.eq_of_beq_eq_true,fun e => e ▸ same_number i⟩

/-- The left move at the origin stays there. -/
theorem move_iff : ∀ m, Moves h (direction m) j ↔ j = advance h m
  | .left =>
    ⟨fun a => a.elim (fun b => b.2.elim
      (fun e => e.2.trans (congrArg Nat.pred e.1.symm))
      (fun e => congrArg Nat.pred e))
      (fun b => b.elim (fun c => nomatch c.1) (fun c => nomatch c.1)),
     fun e => .inl ⟨rfl, (Nat.lt_or_eq_of_le (Nat.zero_le h)).elim
       (fun hi => .inr ((congrArg Nat.succ e).trans (Nat.succ_pred_eq_of_pos hi)))
       (fun z => .inl ⟨z.symm,e.trans (congrArg Nat.pred z.symm)⟩)⟩⟩
  | .stay =>
    ⟨fun a => a.elim (fun b => nomatch b.1)
      (fun b => b.elim (fun c => c.2) (fun c => nomatch Nat.succ.inj c.1)),
     fun e => .inr (.inl ⟨rfl,e⟩)⟩
  | .right =>
    ⟨fun a => a.elim (fun b => nomatch b.1)
      (fun b => b.elim (fun c => nomatch Nat.succ.inj c.1) (fun c => c.2.symm)),
     fun e => .inr (.inr ⟨rfl,e.symm⟩)⟩

theorem fields {u b w : Nat} (r : Instruction Nat Nat) :
    ((u == r.next) && (b == r.write) && (w == direction r.move)) = true ↔
      u = r.next ∧ b = r.write ∧ w = direction r.move :=
  ⟨fun yes =>
    have both := (and_bit _ _).mpr yes
    have first := (and_bit _ _).mpr both.1
    ⟨number.mp first.1,number.mp first.2,number.mp both.2⟩,
   fun ok => (and_bit _ _).mp
    ⟨(and_bit _ _).mp ⟨number.mpr ok.1,number.mpr ok.2.1⟩,number.mpr ok.2.2⟩⟩

variable (M : Machine Q Γ)

def Fits (L R n : Nat) :=
  n+n ≤ L ∧ 2 ≤ R ∧ R ≤ L ∧ M.states.length ≤ R ∧ M.symbols.length ≤ R

theorem state_le (states : M.states.length ≤ R) (s : Q) : stateIndex M s ≤ R :=
  Nat.le_of_lt (Roster.state_lt M states s)

theorem symbol_le (symbols : M.symbols.length ≤ R) (c : Γ) : symbolIndex M c ≤ R :=
  Nat.le_of_lt (Roster.symbol_lt M symbols c)

theorem start (p : ProgramAt z R (describe M)) (hq : q ≤ R) :
    z.flag 0 q ↔ q = stateIndex M M.start :=
  (bit_congr (p 0 q 0 0 0 0 (by decide) hq
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))).trans number

theorem blank (p : ProgramAt z R (describe M)) (ha : a ≤ R) :
    z.flag 1 a ↔ a = symbolIndex M M.blank :=
  (bit_congr (p 1 a 0 0 0 0 (by decide) ha
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))).trans number

theorem letter (p : ProgramAt z R (describe M)) (ha : a ≤ R) :
    ∀ v, z.letter v a ↔ a = symbolIndex M (M.code v)
  | false =>
    have off : z.flag 2 a ↔ a = symbolIndex M (M.code false) :=
      (bit_congr (p 2 a 0 0 0 0 (by decide) ha
        (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))).trans number
    ⟨fun yes => yes.elim (fun h => off.mp h.2) (fun h => nomatch h.1),
     fun eq => .inl ⟨rfl,off.mpr eq⟩⟩
  | true =>
    have on : z.flag 3 a ↔ a = symbolIndex M (M.code true) :=
      (bit_congr (p 3 a 0 0 0 0 (by decide) ha
        (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))).trans number
    ⟨fun yes => yes.elim (fun h => nomatch h.1) (fun h => on.mp h.2),
     fun eq => .inr ⟨rfl,on.mpr eq⟩⟩

theorem answer (p : ProgramAt z R (describe M)) {s : Q} (hq : stateIndex M s ≤ R) :
    z.flag 4 (stateIndex M s) ↔ M.accept s = true :=
  bit_congr ((p 4 _ 0 0 0 0 (by decide) hq
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)).trans (accept_ok M s))

theorem rule (p : ProgramAt z R (describe M)) {s : Q} {c : Γ}
    (hq : stateIndex M s ≤ R) (ha : symbolIndex M c ≤ R)
    (hu : u ≤ R) (hb : b ≤ R) (hw : w ≤ R) :
    z.program 5 (stateIndex M s) (symbolIndex M c) u b w = true ↔
      u = stateIndex M (M.rule s c).next ∧ b = symbolIndex M (M.rule s c).write ∧
      w = direction (M.rule s c).move := by
  let r := (describe M).rule (stateIndex M s) (symbolIndex M c)
  have raw := (bit_congr (p 5 _ _ u b w (by decide) hq ha hu hb hw)).trans
    (fields (u := u) (b := b) (w := w) r)
  unfold r at raw
  rw [rule_ok M s c] at raw
  exact raw

end PNP.Pure.Tape.Universal.TableauProof

#print axioms PNP.Pure.Tape.Universal.TableauProof.same_number
#print axioms PNP.Pure.Tape.Universal.TableauProof.number
#print axioms PNP.Pure.Tape.Universal.TableauProof.move_iff
#print axioms PNP.Pure.Tape.Universal.TableauProof.fields
#print axioms PNP.Pure.Tape.Universal.TableauProof.state_le
#print axioms PNP.Pure.Tape.Universal.TableauProof.symbol_le
#print axioms PNP.Pure.Tape.Universal.TableauProof.start
#print axioms PNP.Pure.Tape.Universal.TableauProof.blank
#print axioms PNP.Pure.Tape.Universal.TableauProof.letter
#print axioms PNP.Pure.Tape.Universal.TableauProof.answer
#print axioms PNP.Pure.Tape.Universal.TableauProof.rule
