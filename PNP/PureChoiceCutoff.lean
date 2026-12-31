import PNP.PureChoiceFrame

/-!
# A common test window independent of the target

A cutoff for pair tests decides a restricted family of LPO instances.
The cutoff can be used uniformly for all locally approximable languages.
It does not follow from agreement with an arbitrary target at a single
window that the target has a global representative.
-/

namespace PNP.Pure.Tape.Window.Choice

open PNP.Pure.Tape.Roster

variable {r : Frame} {b : Nat} {e d : Entry} {F : Family}

def PairSplit (r : Frame) : Prop :=
  ∀ e ∈ entries r.cap, ∀ d ∈ entries r.cap,
    (∀ n, pairBit r e d n = true) ∨ ∃ n, pairBit r e d n = false

def Pins (r : Frame) (e d : Entry) (b : Nat) :=
  pairBit r e d b = true → ∀ n, pairBit r e d n = true

def Cutoff (r : Frame) (b : Nat) :=
  ∀ e ∈ entries r.cap, ∀ d ∈ entries r.cap, Pins r e d b

theorem pins_up {n : Nat} (le : b ≤ n) (h : Pins r e d b) : Pins r e d n :=
  fun good => h (pair_down le good)

theorem pair_split_of_lpo (lpo : LPO) (r : Frame) : PairSplit r := by
  intro e _ d _
  exact (lpo (fun n => !pairBit r e d n)).elim
    (fun yes => .inl (fun n => (not_false _).mp (yes n)))
    fun no => no.elim fun n hit => .inr ⟨n,Bool.eq_false_iff.mpr ((invert_iff _).mp hit)⟩

theorem cutoff_iff : (∃ b, Cutoff r b) ↔ PairSplit r := by
  constructor
  · intro uniform e he d hd
    obtain ⟨b,pin⟩ := uniform
    cases ok : pairBit r e d b with
    | true => exact .inl (pin e he d hd ok)
    | false => exact .inr ⟨b,ok⟩
  · intro split
    apply common_bound (entries r.cap)
      (fun e n => ∀ d ∈ entries r.cap, Pins r e d n)
      (fun _ _ _ le h d hd => pins_up le (h d hd))
    intro e he
    apply common_bound (entries r.cap) (Pins r e) (fun _ _ _ le => pins_up le)
    intro d hd
    exact (split e he d hd).elim
      (fun all => ⟨0,fun _ => all⟩)
      fun no => no.elim fun n bad => ⟨n,fun h => (Bool.eq_false_iff.mp bad h).elim⟩

theorem cutoff_double (r : Frame) : ¬ ¬∃ b, Cutoff r b := by
  intro no
  have dn : ¬ ¬PairSplit r := by
    apply finite_double
    intro e _
    apply finite_double
    intro d _ refute
    apply refute
    left
    intro n
    cases h : pairBit r e d n with
    | true => rfl
    | false => exact (refute (.inr ⟨n,h⟩)).elim
  exact dn (fun split => no (cutoff_iff.mpr split))

theorem pinned_forever (pin : Cutoff r b) (all : ∀ n, DFit r n F)
    (he : e ∈ entries r.cap) (valid : Valid r F e b) : ∀ n, Valid r F e n := by
  intro n
  obtain ⟨d,hd,agree⟩ := roster_iff.mp (all (b+n))
  have early := valid_down (Nat.le_add_right _ _) agree
  have forever := pin e he d hd (valid_joint valid early)
  exact (valid_exchange (forever n)).mpr (valid_down (Nat.le_add_left _ _) agree)

theorem fixed_of_cutoff (pin : Cutoff r b) (all : ∀ n, DFit r n F) : Fixed r F := by
  obtain ⟨e,mem,valid⟩ := roster_iff.mp (all b)
  exact fixed_iff_roster.mpr ⟨e,mem,pinned_forever pin all mem valid⟩

theorem fixed_of_pair_split (split : PairSplit r) (all : ∀ n, DFit r n F) : Fixed r F :=
  (cutoff_iff.mpr split).elim fun _ pin => fixed_of_cutoff pin all

theorem common_window_double (r : Frame) :
    ¬ ¬∃ b, ∀ F, (∀ n, DFit r n F) →
      ∀ e ∈ entries r.cap, Valid r F e b → ∀ n, Valid r F e n :=
  fun no => cutoff_double r fun h => h.elim fun b pin =>
    no ⟨b,fun _ all _ => pinned_forever pin all⟩


end PNP.Pure.Tape.Window.Choice

#print axioms PNP.Pure.Tape.Window.Choice.pins_up
#print axioms PNP.Pure.Tape.Window.Choice.pair_split_of_lpo
#print axioms PNP.Pure.Tape.Window.Choice.cutoff_iff
#print axioms PNP.Pure.Tape.Window.Choice.cutoff_double
#print axioms PNP.Pure.Tape.Window.Choice.pinned_forever
#print axioms PNP.Pure.Tape.Window.Choice.fixed_of_cutoff
#print axioms PNP.Pure.Tape.Window.Choice.fixed_of_pair_split
#print axioms PNP.Pure.Tape.Window.Choice.common_window_double
