import PNP.PureRoster
import PNP.PureWindowTest
import PNP.PureWindowGap

/-!
# Replace quantification over machines and languages in a window by a bit

A verifier has to halt on the entire enlarged window, not merely on
concatenations. A decider must both halt and agree on the window.
The two rosters can have different size caps, and the result does
not bound the cost of evaluating the finite predicate.
-/

namespace PNP.Pure.Tape.Window

open PNP.Pure.Tape.Roster

variable {F : Family} {r s : Frame} {b : Nat} {q : Nat → Nat}

def appears (f : Entry → Bool) : List Entry → Bool
  | [] => false
  | e :: es => f e || appears f es

theorem appears_iff (f : Entry → Bool) (es : List Entry) :
    appears f es = true ↔ ∃ e ∈ es, f e = true := by
  induction es with
  | nil => exact ⟨fun h => (nomatch h),fun h => h.elim fun _ he => nomatch he.1⟩
  | cons e es ih =>
    exact (or_bit _ _).symm.trans
      ⟨fun h => h.elim (fun yes => ⟨e,.head _,yes⟩)
        fun hit => (ih.mp hit).elim fun u hu => ⟨u,.tail _ hu.1,hu.2⟩,
       fun h => h.elim fun u hu => match hu.1 with
         | .head _ => .inl hu.2
         | .tail _ mem => .inr (ih.mpr ⟨u,mem,hu.2⟩)⟩

theorem invert_iff (a : Bool) : (!a) = true ↔ ¬ a = true := by
  cases a
  · exact ⟨fun _ h => (nomatch h),fun _ => rfl⟩
  · exact ⟨fun h => (nomatch h),fun h => (h rfl).elim⟩

def matchBit (s : Frame) (b : Nat) (g : (n : Nat) → Word n → Bool) : Bool :=
  appears (fun e => stopsBit e.machine s b && agreesBit e.machine s b g) (entries s.cap)

theorem matches_iff (s : Frame) (b : Nat) (g : (n : Nat) → Word n → Bool)
    (same : ∀ n (x y : Word n), Same x y → g n x = g n y) :
    matchBit s b g = true ↔ DFit s b (fun n x => g n x = true) := by
  apply (appears_iff _ _).trans
  constructor
  · intro h
    obtain ⟨e,mem,bits⟩ := h
    have ok := (and_bit _ _).mpr bits
    exact ⟨_,_,e.machine,sound mem,(stops_iff _ _ _).mp ok.1,
      (agrees_iff _ _ _ _ same).mp ok.2⟩
  · intro fit
    obtain ⟨Q,Γ,M,size,stop,agree⟩ := fit
    obtain ⟨e,mem,eq⟩ := complete M size.1 size.2
    refine ⟨e,mem,(and_bit _ _).mp ⟨(stops_iff _ _ _).mpr ?_,
      (agrees_iff _ _ _ _ same).mpr ?_⟩⟩
    · exact fun n hn x => (eq n x _).1.trans (stop n hn x)
    · exact fun n hn x => (agree n hn x).trans (bit_congr (eq n x _).2.symm)

def shownBy (e : Entry) (r : Frame) (q : Nat → Nat) : Family :=
  fun n x => verifyBit e.machine r q n x = true

theorem shownBy_fit {e : Entry} (mem : e ∈ entries r.cap)
    (stop : Stops e.machine r (b+q b)) : NFit r q b (shownBy e r q) :=
  ⟨_,_,e.machine,sound mem,stop,fun n _ x => verify_iff _ _ _ n x⟩

theorem NFit.entry (fit : NFit r q b F) :
    ∃ e ∈ entries r.cap, Stops e.machine r (b+q b) ∧ Agree F (shownBy e r q) b := by
  obtain ⟨Q,Γ,M,size,stop,agree⟩ := fit
  obtain ⟨e,mem,eq⟩ := complete M size.1 size.2
  refine ⟨e,mem,fun n hn x => (eq n x _).1.trans (stop n hn x),?_⟩
  intro n hn x
  exact (agree n hn x).trans <| Iff.trans
    ⟨fun yes => yes.elim fun y h => ⟨y,(eq _ _ _).2.trans h⟩,
     fun yes => yes.elim fun y h => ⟨y,(eq _ _ _).2.symm.trans h⟩⟩
    (verify_iff e.machine r q n x).symm

theorem shownBy_iff (e : Entry) (r : Frame) (q : Nat → Nat) (s : Frame) (b : Nat) :
    matchBit s b (verifyBit e.machine r q) = true ↔ DFit s b (shownBy e r q) :=
  matches_iff s b _ (fun _ _ _ h => verify_same _ _ _ h)

def failsAt (r : Frame) (q : Nat → Nat) (s : Frame) (b : Nat) : Bool :=
  appears (fun e => stopsBit e.machine r (b+q b) &&
    !(matchBit s b (verifyBit e.machine r q))) (entries r.cap)

theorem fails_iff (r : Frame) (q : Nat → Nat) (s : Frame) (b : Nat) :
    failsAt r q s b = true ↔ ∃ F, NFit r q b F ∧ ¬DFit s b F := by
  apply (appears_iff _ _).trans
  constructor
  · intro yes
    obtain ⟨e,mem,bits⟩ := yes
    have ok := (and_bit _ _).mpr bits
    exact ⟨shownBy e r q,shownBy_fit mem ((stops_iff _ _ _).mp ok.1),
      fun fit => (invert_iff _).mp ok.2 ((shownBy_iff _ _ _ _ _).mpr fit)⟩
  · intro miss
    obtain ⟨F,fit,hard⟩ := miss
    obtain ⟨e,mem,stop,agree⟩ := fit.entry
    exact ⟨e,mem,(and_bit _ _).mp ⟨(stops_iff _ _ _).mpr stop,
      (invert_iff _).mpr fun ok => hard
        (((shownBy_iff e r q s b).mp ok).transfer agree)⟩⟩

theorem challenge_iff (r : Frame) (q : Nat → Nat) (s : Frame) :
    Challenge r q s ↔ ∃ b, failsAt r q s b = true :=
  ⟨fun h => h.elim fun b lose => ⟨b,(fails_iff _ _ _ _).mpr lose⟩,
   fun h => h.elim fun b lose => ⟨b,(fails_iff _ _ _ _).mp lose⟩⟩

theorem match_or_miss (fit : NFit r q b F) (s : Frame) :
    DFit s b F ∨ ¬DFit s b F := by
  obtain ⟨e,mem,stop,agree⟩ := fit.entry
  have reverse : Agree (shownBy e r q) F b := fun n hn x => (agree n hn x).symm
  cases h : matchBit s b (verifyBit e.machine r q) with
  | true => exact .inl (((shownBy_iff _ _ _ _ _).mp h).transfer agree)
  | false => exact .inr fun ok =>
    Bool.noConfusion (h.symm.trans ((shownBy_iff _ _ _ _ _).mpr (ok.transfer reverse)))

theorem passing_iff (r : Frame) (q : Nat → Nat) (s : Frame) (b : Nat) :
    failsAt r q s b = false ↔ ∀ F, NFit r q b F → DFit s b F := by
  constructor
  · intro pass F fit
    exact (match_or_miss fit s).elim id fun hard =>
      Bool.noConfusion (pass.symm.trans ((fails_iff _ _ _ _).mpr ⟨F,fit,hard⟩))
  · intro good
    cases h : failsAt r q s b with
    | false => rfl
    | true => exact ((fails_iff _ _ _ _).mp h).elim fun F gap => (gap.2 (good F gap.1)).elim

theorem dominates_iff (r : Frame) (q : Nat → Nat) (s : Frame) :
    Dominates r q s ↔ ∀ b, failsAt r q s b = false :=
  ⟨fun h b => (passing_iff _ _ _ b).mpr (h b),fun h b => (passing_iff _ _ _ _).mp (h b)⟩

end PNP.Pure.Tape.Window

#print axioms PNP.Pure.Tape.Window.appears_iff
#print axioms PNP.Pure.Tape.Window.invert_iff
#print axioms PNP.Pure.Tape.Window.matches_iff
#print axioms PNP.Pure.Tape.Window.shownBy_fit
#print axioms PNP.Pure.Tape.Window.NFit.entry
#print axioms PNP.Pure.Tape.Window.shownBy_iff
#print axioms PNP.Pure.Tape.Window.fails_iff
#print axioms PNP.Pure.Tape.Window.challenge_iff
#print axioms PNP.Pure.Tape.Window.match_or_miss
#print axioms PNP.Pure.Tape.Window.passing_iff
#print axioms PNP.Pure.Tape.Window.dominates_iff
