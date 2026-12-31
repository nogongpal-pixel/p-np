import PNP.PureClockClosure
import PNP.PureWindowShort
import PNP.PureChoiceFrame

/-!
# A single verifier on all windows

The verifier, its clock and its certificate length are fixed before
the decider budget or the window is chosen. Only the decider list is
searched by the test. No cost bound on evaluating the bit is asserted.
-/

namespace PNP.Pure.Tape.Slice

open PNP.Pure.Tape.Window

variable {Q Γ : Type} {F V : Family} {M : Machine Q Γ}
  {r s t : Frame} {q : Nat → Nat} {a b i d : Nat}

def language (M : Machine Q Γ) (r : Frame) (q : Nat → Nat) : Family :=
  fun n x => verifyBit M r q n x = true

def Shows (M : Machine Q Γ) (r : Frame) (q : Nat → Nat) (F : Family) :=
  ∀ n (x : Word n), F n x ↔ language M r q n x

theorem shows (M : Machine Q Γ) (r : Frame) (q : Nat → Nat) :
    Shows M r q (language M r q) :=
  fun _ _ => Iff.rfl

theorem language_iff (M : Machine Q Γ) (r : Frame) (q : Nat → Nat)
    (n : Nat) (x : Word n) :
    language M r q n x ↔ ∃ y : Word (q n), M.result (append x y) (r.time (n+q n)) = true :=
  verify_iff M r q n x

theorem shows_of_decides (ok : M.Decides r.time V)
    (spec : ∀ n (x : Word n), F n x ↔ ∃ y : Word (q n), V (n+q n) (append x y)) :
    Shows M r q F :=
  fun n x => (spec n x).trans <| Iff.trans
    ⟨fun h => h.elim fun y hy => ⟨y,(ok _ _).2.mp hy⟩,
     fun h => h.elim fun y hy => ⟨y,(ok _ _).2.mpr hy⟩⟩ (verify_iff M r q n x).symm

/-- Clocking makes the observed result bit total even for a verifier
that has yet to halt. Certificate lengths still need a polynomial. -/
theorem Shows.in_np (h : Shows M r q F) (poly : Poly q) : InNP F :=
  ⟨_,q,Transfer.clocked M r.bound,poly,fun n x =>
    (h n x).trans (language_iff M r q n x)⟩

theorem language_np (M : Machine Q Γ) (r : Frame) (poly : Poly q) :
    InNP (language M r q) :=
  (shows M r q).in_np poly

def missAt (M : Machine Q Γ) (r : Frame) (q : Nat → Nat) (s : Frame) (b : Nat) :=
  !matchBit s b (verifyBit M r q)

def miss (M : Machine Q Γ) (r : Frame) (q : Nat → Nat) (d b : Nat) :=
  missAt M r q (budget d) b

theorem Shows.match_iff (h : Shows M r q F) (s : Frame) (b : Nat) :
    matchBit s b (verifyBit M r q) = true ↔ DFit s b F :=
  (matches_iff s b (verifyBit M r q) (fun _ _ _ same => verify_same M r q same)).trans
    ⟨fun fit => fit.transfer (fun n _ x => h n x),
     fun fit => fit.transfer (fun n _ x => (h n x).symm)⟩

theorem Shows.missAt_iff (h : Shows M r q F) (s : Frame) (b : Nat) :
    missAt M r q s b = true ↔ ¬ DFit s b F :=
  (invert_iff _).trans
    ⟨fun no fit => no ((h.match_iff s b).mpr fit),
     fun no ok => no ((h.match_iff s b).mp ok)⟩

theorem Shows.passAt_iff (h : Shows M r q F) (s : Frame) (b : Nat) :
    missAt M r q s b = false ↔ DFit s b F :=
  (Choice.not_false _).trans (h.match_iff s b)

theorem Shows.miss_iff (h : Shows M r q F) (d b : Nat) :
    miss M r q d b = true ↔ ¬ DFit (budget d) b F :=
  h.missAt_iff _ _

theorem Shows.pass_iff (h : Shows M r q F) (d b : Nat) :
    miss M r q d b = false ↔ DFit (budget d) b F :=
  h.passAt_iff _ _

theorem missAt_iff (M : Machine Q Γ) (r : Frame) (q : Nat → Nat) (s : Frame) (b : Nat) :
    missAt M r q s b = true ↔ ¬ DFit s b (language M r q) :=
  (shows M r q).missAt_iff s b

theorem miss_iff (M : Machine Q Γ) (r : Frame) (q : Nat → Nat) (d b : Nat) :
    miss M r q d b = true ↔ ¬ DFit (budget d) b (language M r q) :=
  (shows M r q).miss_iff d b

theorem pass_iff (M : Machine Q Γ) (r : Frame) (q : Nat → Nat) (d b : Nat) :
    miss M r q d b = false ↔ DFit (budget d) b (language M r q) :=
  (shows M r q).pass_iff d b

theorem missAt_mono (less : Below t s) (more : a ≤ b)
    (hit : missAt M r q s a = true) : missAt M r q t b = true :=
  (missAt_iff _ _ _ _ _).mpr fun fit =>
    (missAt_iff _ _ _ _ _).mp hit ((fit.restrict more).weaken less)

theorem miss_mono (less : i ≤ d) (more : a ≤ b)
    (hit : miss M r q d a = true) : miss M r q i b = true :=
  missAt_mono (bigger less) more hit

theorem miss_up (more : a ≤ b) (hit : miss M r q d a = true) :
    miss M r q d b = true :=
  miss_mono (Nat.le_refl _) more hit

theorem miss_down (less : i ≤ d) (hit : miss M r q d b = true) :
    miss M r q i b = true :=
  miss_mono less (Nat.le_refl _) hit

theorem pass_mono (less : i ≤ d) (more : a ≤ b)
    (passed : miss M r q i b = false) : miss M r q d a = false :=
  Bool.eq_false_iff.mpr fun hit => Bool.eq_false_iff.mp passed (miss_mono less more hit)

end PNP.Pure.Tape.Slice

#print axioms PNP.Pure.Tape.Slice.shows
#print axioms PNP.Pure.Tape.Slice.language_iff
#print axioms PNP.Pure.Tape.Slice.shows_of_decides
#print axioms PNP.Pure.Tape.Slice.Shows.in_np
#print axioms PNP.Pure.Tape.Slice.language_np
#print axioms PNP.Pure.Tape.Slice.Shows.match_iff
#print axioms PNP.Pure.Tape.Slice.Shows.missAt_iff
#print axioms PNP.Pure.Tape.Slice.Shows.passAt_iff
#print axioms PNP.Pure.Tape.Slice.Shows.miss_iff
#print axioms PNP.Pure.Tape.Slice.Shows.pass_iff
#print axioms PNP.Pure.Tape.Slice.missAt_iff
#print axioms PNP.Pure.Tape.Slice.miss_iff
#print axioms PNP.Pure.Tape.Slice.pass_iff
#print axioms PNP.Pure.Tape.Slice.missAt_mono
#print axioms PNP.Pure.Tape.Slice.miss_mono
#print axioms PNP.Pure.Tape.Slice.miss_up
#print axioms PNP.Pure.Tape.Slice.miss_down
#print axioms PNP.Pure.Tape.Slice.pass_mono
