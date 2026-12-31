import PNP.PureChoiceCutoff

/-!
# Applications to targets given by a single Boolean labeling

NP membership gives one global labeling via the existing enumeration. The
finite selection principle suffices to keep the very same machine frame.
The converse reductions for arbitrary Boolean tests do not assert that the
particular machine tests realize all sequences of Boolean values.
-/

namespace PNP.Pure.Tape.Window.Choice

open PNP.Pure.Tape.Roster PNP.Pure.Tape.Index

variable {r : Frame} {F : Family} {b : Nat} {e : Entry} {i : Nat}
  {g : (n : Nat) → Word n → Bool}

def Labels (F : Family) (g : (n : Nat) → Word n → Bool) :=
  (∀ n (x : Word n), F n x ↔ g n x = true) ∧
  ∀ n (x y : Word n), Same x y → g n x = g n y

theorem np_labels (np : InNP F) : ∃ i, Labels F (npListing i) :=
  (covers_np np).elim fun i ok => ⟨i,ok,fun _ _ _ h => npListing_same i h⟩

def testBit (r : Frame) (g : (n : Nat) → Word n → Bool) (e : Entry) (b : Nat) :=
  stopsBit e.machine r b && agreesBit e.machine r b g

theorem test_iff (lab : Labels F g) : testBit r g e b = true ↔ Valid r F e b := by
  have agree := agrees_iff e.machine r b g lab.2
  exact (and_bit _ _).symm.trans
    ⟨fun h => ⟨(stops_iff _ _ _).mp h.1,fun n le x =>
       (lab.1 n x).trans (agree.mp h.2 n le x)⟩,
     fun h => ⟨(stops_iff _ _ _).mpr h.1,agree.mpr (fun n le x =>
       (lab.1 n x).symm.trans (h.2 n le x))⟩⟩

theorem test_decreases (lab : Labels F g) (r : Frame) : Decreasing (testBit r g) :=
  fun _ _ _ le h => (test_iff lab).mpr (valid_down le ((test_iff lab).mp h))

theorem covered_iff (lab : Labels F g) :
    Covered (entries r.cap) (testBit r g) b ↔ DFit r b F :=
  Iff.trans
    ⟨fun h => h.elim fun e he => ⟨e,he.1,(test_iff lab).mp he.2⟩,
     fun h => h.elim fun e he => ⟨e,he.1,(test_iff lab).mpr he.2⟩⟩
    roster_iff.symm

theorem selected_iff (lab : Labels F g) :
    Selected (entries r.cap) (testBit r g) ↔ Fixed r F :=
  Iff.trans
    ⟨fun h => h.elim fun e he => ⟨e,he.1,fun n => (test_iff lab).mp (he.2 n)⟩,
     fun h => h.elim fun e he => ⟨e,he.1,fun n => (test_iff lab).mpr (he.2 n)⟩⟩
    fixed_iff_roster.symm

theorem fixed_of_llpo (llpo : LLPO) (lab : Labels F g) (all : ∀ b, DFit r b F) :
    Fixed r F :=
  (selected_iff lab).mp (select_of_llpo llpo _ _ (test_decreases lab r)
    (fun b => (covered_iff lab).mpr (all b)))

theorem fail_of_markov (mp : Markov) (lab : Labels F g) (bad : ¬Fixed r F) :
    ∃ b, ¬DFit r b F :=
  (failure_of_markov mp _ _ (test_decreases lab r)
    (fun yes => bad ((selected_iff lab).mp yes))).elim
      fun b no => ⟨b,fun fit => no ((covered_iff lab).mpr fit)⟩

theorem split_of_lpo (lpo : LPO) (lab : Labels F g) (r : Frame) :
    Fixed r F ∨ ∃ b, ¬DFit r b F :=
  (dichotomy_of_lpo lpo _ _ (test_decreases lab r)).elim
    (fun h => .inl ((selected_iff lab).mp h))
    fun no => no.elim fun b bad => .inr ⟨b,fun h => bad ((covered_iff lab).mpr h)⟩

/-- The Boolean choices needed here only involve fixed pairs and the
one given label code. -/
def CodeChoice (r : Frame) (i : Nat) : Prop :=
  ∀ e ∈ entries r.cap, ∀ d ∈ entries r.cap,
    (∀ b, firstLoss (pairBit r e d) b = true → testBit r (npListing i) e b = true) ∨
    (∀ b, firstLoss (pairBit r e d) b = true → testBit r (npListing i) e b = false)

theorem code_choice_of_llpo (llpo : LLPO) (r : Frame) (i : Nat) : CodeChoice r i :=
  fun _ _ _ _ => boolean_iff.mpr llpo _ (loss_single _) _

theorem fixed_of_code_choice (label : Labels F (npListing i)) (choice : CodeChoice r i)
    (all : ∀ b, DFit r b F) : Fixed r F := by
  apply fixed_iff_roster.mpr
  apply select_by_comparison _ _ _ (fun b => roster_iff.mp (all b))
  intro e he d hd
  apply loss_compare _ _ (pairBit r e d) valid_down valid_down
    (fun _ => valid_joint) (fun _ => valid_exchange)
  exact (choice e he d hd).elim
    (fun yes => .inl fun b hit => (test_iff label).mp (yes b hit))
    fun no => .inr fun b hit h => Bool.eq_false_iff.mp (no b hit) ((test_iff label).mpr h)

theorem np_fixed_iff (llpo : LLPO) (np : InNP F) :
    Fixed r F ↔ ∀ b, DFit r b F :=
  (np_labels np).elim fun _ lab => ⟨fixed_approx,fixed_of_llpo llpo lab⟩

theorem np_in_p_iff (llpo : LLPO) (np : InNP F) :
    InP F ↔ ∃ r, ∀ b, DFit r b F :=
  ⟨global_d,fun h => h.elim fun _ all => fixed_in_p ((np_fixed_iff llpo np).mpr all)⟩

theorem np_not_in_p_iff (mp : Markov) (np : InNP F) :
    ¬InP F ↔ ∀ r, ∃ b, ¬DFit r b F :=
  (np_labels np).elim fun _ lab =>
    ⟨fun hard _ => fail_of_markov mp lab fun h => hard (fixed_in_p h),
     fun no => not_in_p_iff.mpr fun r all => (no r).elim fun b bad => bad (all b)⟩


end PNP.Pure.Tape.Window.Choice

#print axioms PNP.Pure.Tape.Window.Choice.np_labels
#print axioms PNP.Pure.Tape.Window.Choice.test_iff
#print axioms PNP.Pure.Tape.Window.Choice.test_decreases
#print axioms PNP.Pure.Tape.Window.Choice.covered_iff
#print axioms PNP.Pure.Tape.Window.Choice.selected_iff
#print axioms PNP.Pure.Tape.Window.Choice.fixed_of_llpo
#print axioms PNP.Pure.Tape.Window.Choice.fail_of_markov
#print axioms PNP.Pure.Tape.Window.Choice.split_of_lpo
#print axioms PNP.Pure.Tape.Window.Choice.code_choice_of_llpo
#print axioms PNP.Pure.Tape.Window.Choice.fixed_of_code_choice
#print axioms PNP.Pure.Tape.Window.Choice.np_fixed_iff
#print axioms PNP.Pure.Tape.Window.Choice.np_in_p_iff
#print axioms PNP.Pure.Tape.Window.Choice.np_not_in_p_iff
