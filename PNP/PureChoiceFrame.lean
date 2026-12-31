import PNP.PureChoiceRows

/-!
# Selecting from a fixed machine roster

The only colors used below are indexed by the first window
at which two particular roster entries fail to halt and agree together.
All the implications preserve the given cap and polynomial clock.
-/

namespace PNP.Pure.Tape.Window.Choice

open PNP.Pure.Tape.Roster

variable {r : Frame} {F : Family} {b : Nat} {e d : Entry}

def Valid (r : Frame) (F : Family) (e : Entry) (b : Nat) :=
  Stops e.machine r b ∧ Decides e.machine r b F

def Fixed (r : Frame) (F : Family) :=
  ∃ (Q Γ : Type) (M : Machine Q Γ), Within M r ∧ M.Decides r.time F

theorem fixed_in_p (h : Fixed r F) : InP F :=
  h.elim fun Q h => h.elim fun Γ h => h.elim fun M h => ⟨Q,Γ,M,_,r.bound,h.2⟩

theorem fixed_approx (h : Fixed r F) (b : Nat) : DFit r b F := by
  obtain ⟨Q,Γ,M,size,ok⟩ := h
  exact ⟨Q,Γ,M,size,fun n _ x => (ok n x).1,fun n _ x => (ok n x).2⟩

theorem valid_down {i : Nat} (le : i ≤ b) (h : Valid r F e b) : Valid r F e i :=
  ⟨fun n hn => h.1 n (Nat.le_trans hn le),fun n hn => h.2 n (Nat.le_trans hn le)⟩

theorem roster_iff : DFit r b F ↔ ∃ e ∈ entries r.cap, Valid r F e b := by
  constructor
  · intro fit
    obtain ⟨Q,Γ,M,size,stop,ok⟩ := fit
    obtain ⟨e,mem,eq⟩ := complete M size.1 size.2
    exact ⟨e,mem,fun n le x => (eq n x _).1.trans (stop n le x),
      fun n le x => (ok n le x).trans (bit_congr (eq n x _).2.symm)⟩
  · exact fun h => h.elim fun e he => ⟨_,_,e.machine,sound he.1,he.2⟩

theorem fixed_iff_roster : Fixed r F ↔ ∃ e ∈ entries r.cap, ∀ b, Valid r F e b := by
  constructor
  · intro fixed
    obtain ⟨Q,Γ,M,size,ok⟩ := fixed
    obtain ⟨e,mem,eq⟩ := complete M size.1 size.2
    exact ⟨e,mem,fun _ =>
      ⟨fun n _ x => (eq n x _).1.trans (ok n x).1,
       fun n _ x => (ok n x).2.trans (bit_congr (eq n x _).2.symm)⟩⟩
  · exact fun h => h.elim fun e he => ⟨_,_,e.machine,sound he.1,fun n x =>
      ⟨(he.2 n).1 n (Nat.le_refl _) x,(he.2 n).2 n (Nat.le_refl _) x⟩⟩

/-- Both machines halt and their outputs agree on the entire window.
The target language does not enter this test. -/
def pairBit (r : Frame) (e d : Entry) (b : Nat) : Bool :=
  stopsBit e.machine r b && stopsBit d.machine r b &&
    agreesBit d.machine r b (fun n x => e.machine.result x (r.time n))

theorem pair_iff : pairBit r e d b = true ↔
    Stops e.machine r b ∧ Stops d.machine r b ∧
    ∀ n, n ≤ b → ∀ x : Word n, e.machine.result x (r.time n) = d.machine.result x (r.time n) := by
  have agree := agrees_iff d.machine r b (fun n x => e.machine.result x (r.time n))
    (fun _ _ _ h => output_same _ h _)
  constructor
  · intro yes
    have h := (and_bit _ _).mpr yes
    have stop := (and_bit _ _).mpr h.1
    exact ⟨(stops_iff _ _ _).mp stop.1,(stops_iff _ _ _).mp stop.2,
      fun n le x => bool_agree (agree.mp h.2 n le x)⟩
  · intro h
    exact (and_bit _ _).mp
      ⟨(and_bit _ _).mp ⟨(stops_iff _ _ _).mpr h.1,(stops_iff _ _ _).mpr h.2.1⟩,
       agree.mpr (fun n le x => bit_congr (h.2.2 n le x))⟩

theorem pair_down {i : Nat} (le : i ≤ b) (h : pairBit r e d b = true) :
    pairBit r e d i = true :=
  have good := pair_iff.mp h
  pair_iff.mpr ⟨fun n hn => good.1 n (Nat.le_trans hn le),
    fun n hn => good.2.1 n (Nat.le_trans hn le),
    fun n hn => good.2.2 n (Nat.le_trans hn le)⟩

theorem valid_joint (x : Valid r F e b) (y : Valid r F d b) : pairBit r e d b = true :=
  pair_iff.mpr ⟨x.1,y.1,fun n le a => bool_agree ((x.2 n le a).symm.trans (y.2 n le a))⟩

theorem valid_exchange (h : pairBit r e d b = true) : Valid r F e b ↔ Valid r F d b :=
  have good := pair_iff.mp h
  ⟨fun x => ⟨good.2.1,fun n le a => (x.2 n le a).trans (bit_congr (good.2.2 n le a))⟩,
   fun y => ⟨good.1,fun n le a => (y.2 n le a).trans (bit_congr (good.2.2 n le a).symm)⟩⟩

theorem valid_or_not (fit : DFit r b F) (e : Entry) : Valid r F e b ∨ ¬Valid r F e b := by
  obtain ⟨d,_,hd⟩ := roster_iff.mp fit
  if h : pairBit r e d b = true then
    exact .inl ((valid_exchange h).mpr hd)
  else
    exact .inr (fun yes => h (valid_joint yes hd))

def FrameChoice (r : Frame) : Prop :=
  ∀ e ∈ entries r.cap, ∀ d ∈ entries r.cap, Extends (firstLoss (pairBit r e d))

theorem frame_choice_double (r : Frame) : ¬ ¬FrameChoice r :=
  finite_double _ _ fun _ _ => finite_double _ _ fun _ _ => extends_double (loss_single _)

theorem frame_choice_of_singleton (choice : SingletonChoice) (r : Frame) : FrameChoice r :=
  fun _ _ _ _ => choice _ (loss_single _)

theorem fixed_of_frame_choice (choice : FrameChoice r) (all : ∀ b, DFit r b F) :
    Fixed r F := by
  apply fixed_iff_roster.mpr
  apply select_by_comparison _ _ _ (fun b => roster_iff.mp (all b))
  intro e he d hd
  exact loss_compare _ _ (pairBit r e d) valid_down valid_down
    (fun _ => valid_joint) (fun _ => valid_exchange)
    (choice e he d hd _ (fun b _ => valid_or_not (all b) e))

theorem fixed_of_singleton (choice : SingletonChoice) (all : ∀ b, DFit r b F) :
    Fixed r F :=
  fixed_of_frame_choice (frame_choice_of_singleton choice r) all

theorem fixed_double_uniform (r : Frame) :
    ¬ ¬∀ F, (∀ b, DFit r b F) → Fixed r F :=
  fun no => frame_choice_double r fun choice => no (fun _ => fixed_of_frame_choice choice)

theorem fixed_double (all : ∀ b, DFit r b F) : ¬ ¬Fixed r F :=
  fun no => fixed_double_uniform r (fun h => no (h F all))

theorem not_in_p_iff : ¬InP F ↔ ∀ r, ¬∀ b, DFit r b F :=
  ⟨fun hard _ all => fixed_double all (fun h => hard (fixed_in_p h)),
   fun no p => (global_d p).elim no⟩


end PNP.Pure.Tape.Window.Choice

#print axioms PNP.Pure.Tape.Window.Choice.fixed_in_p
#print axioms PNP.Pure.Tape.Window.Choice.fixed_approx
#print axioms PNP.Pure.Tape.Window.Choice.valid_down
#print axioms PNP.Pure.Tape.Window.Choice.roster_iff
#print axioms PNP.Pure.Tape.Window.Choice.fixed_iff_roster
#print axioms PNP.Pure.Tape.Window.Choice.pair_iff
#print axioms PNP.Pure.Tape.Window.Choice.pair_down
#print axioms PNP.Pure.Tape.Window.Choice.valid_joint
#print axioms PNP.Pure.Tape.Window.Choice.valid_exchange
#print axioms PNP.Pure.Tape.Window.Choice.valid_or_not
#print axioms PNP.Pure.Tape.Window.Choice.frame_choice_double
#print axioms PNP.Pure.Tape.Window.Choice.frame_choice_of_singleton
#print axioms PNP.Pure.Tape.Window.Choice.fixed_of_frame_choice
#print axioms PNP.Pure.Tape.Window.Choice.fixed_of_singleton
#print axioms PNP.Pure.Tape.Window.Choice.fixed_double_uniform
#print axioms PNP.Pure.Tape.Window.Choice.fixed_double
#print axioms PNP.Pure.Tape.Window.Choice.not_in_p_iff
