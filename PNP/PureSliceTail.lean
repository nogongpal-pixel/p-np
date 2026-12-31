import PNP.PureSliceBit

/-!
# Negative and positive statements about a fixed language

Excluding P gives a doubly negated hit for each budget. Actual hits,
when separately provided, give a common tail for every initial segment
of budgets. No unbounded search principle is used.
-/

namespace PNP.Pure.Tape.Slice

open PNP.Pure.Tape.Window

variable {Q Γ : Type} {F : Family} {M : Machine Q Γ}
  {r s : Frame} {q : Nat → Nat} {a b i d : Nat}

def Hits (M : Machine Q Γ) (r : Frame) (q : Nat → Nat) :=
  ∀ d, ∃ b, miss M r q d b = true

def Tail (M : Machine Q Γ) (r : Frame) (q : Nat → Nat) (d a : Nat) :=
  ∀ i, i ≤ d → ∀ b, a ≤ b → miss M r q i b = true

theorem tail_iff : Tail M r q d a ↔ miss M r q d a = true :=
  ⟨fun all => all d (Nat.le_refl _) a (Nat.le_refl _),
   fun hit _ low _ high => miss_mono low high hit⟩

theorem Shows.not_in_p_iff (h : Shows M r q F) :
    ¬ InP F ↔ ∀ d, ¬ ∀ b, miss M r q d b = false :=
  Choice.not_in_p_iff.trans
    ⟨fun hard d pass => hard (budget d) fun b => (h.pass_iff d b).mp (pass b),
     fun no s all => (Window.covered s).elim fun d le =>
       no d fun b => (h.pass_iff d b).mpr ((all b).weaken le)⟩

theorem not_in_p_iff (M : Machine Q Γ) (r : Frame) (q : Nat → Nat) :
    ¬ InP (language M r q) ↔ ∀ d, ¬ ∀ b, miss M r q d b = false :=
  (shows M r q).not_in_p_iff

theorem Shows.not_in_p_iff_double (h : Shows M r q F) :
    ¬ InP F ↔ ∀ d, ¬ ¬ ∃ b, miss M r q d b = true :=
  h.not_in_p_iff.trans
    ⟨fun hard d no => hard d fun b => Bool.eq_false_iff.mpr (fun hit => no ⟨b,hit⟩),
     fun all d pass => all d fun yes => yes.elim fun b hit => Bool.eq_false_iff.mp (pass b) hit⟩

theorem not_in_p_iff_double (M : Machine Q Γ) (r : Frame) (q : Nat → Nat) :
    ¬ InP (language M r q) ↔ ∀ d, ¬ ¬ ∃ b, miss M r q d b = true :=
  (shows M r q).not_in_p_iff_double

theorem Shows.not_in_p_iff_tail (h : Shows M r q F) :
    ¬ InP F ↔ ∀ d, ¬ ¬ ∃ a, Tail M r q d a :=
  h.not_in_p_iff_double.trans
    ⟨fun hard d no => hard d fun yes => yes.elim fun a hit => no ⟨a,tail_iff.mpr hit⟩,
     fun all d no => all d fun yes => yes.elim fun a tail => no ⟨a,tail_iff.mp tail⟩⟩

theorem Shows.excludes (h : Shows M r q F) (hits : Hits M r q) : ¬ InP F :=
  h.not_in_p_iff_double.mpr fun d no => no (hits d)

theorem Hits.excludes (hits : Hits M r q) : ¬ InP (language M r q) :=
  (shows M r q).excludes hits

theorem simultaneous (hits : Hits M r q) (d : Nat) :
    ∃ a, ∀ i, i ≤ d → ∀ b, a ≤ b → miss M r q i b = true :=
  (hits d).elim fun a hit => ⟨a,tail_iff.mpr hit⟩

theorem hits_iff_tails : Hits M r q ↔ ∀ d, ∃ a, Tail M r q d a :=
  ⟨simultaneous,fun all d => (all d).elim fun a tail => ⟨a,tail_iff.mp tail⟩⟩

theorem frame_tail (hits : Hits M r q) (s : Frame) :
    ∃ a, ∀ t, Below t s → ∀ b, a ≤ b → missAt M r q t b = true :=
  (Window.covered s).elim fun d big => (hits d).elim fun a hit =>
    ⟨a,fun _ small _ le => missAt_mono
      ⟨Nat.le_trans small.1 big.1,fun n => Nat.le_trans (small.2 n) (big.2 n)⟩ le hit⟩

/-- At a fixed window, sufficiently large decider budgets always pass. -/
theorem short (M : Machine Q Γ) (r : Frame) (q : Nat → Nat)
    (le : 2^(b+1)+2 ≤ d+3) : miss M r q d b = false :=
  (pass_iff _ _ _ _ _).mpr
    ((table_fit b (verifyBit M r q) (fun _ _ _ same => verify_same M r q same)).weaken
      (table_below le))

theorem size_needed (hit : miss M r q d b = true) : d+3 < 2^(b+1)+2 :=
  Nat.lt_of_not_ge fun le => Bool.eq_false_iff.mp (short M r q le) hit

def Begins (M : Machine Q Γ) (r : Frame) (q : Nat → Nat) (d a : Nat) :=
  Choice.firstBit (miss M r q d) a = true

theorem begins_iff : Begins M r q d a ↔ ∀ b, miss M r q d b = true ↔ a ≤ b := by
  apply (Choice.first_iff _ _).trans
  constructor
  · intro start b
    exact ⟨fun hit => Nat.le_of_not_lt fun lt => Bool.eq_false_iff.mp (start.2 b lt) hit,
      fun le => miss_up le start.1⟩
  · intro cut
    exact ⟨(cut a).mpr (Nat.le_refl _),fun b lt =>
      Bool.eq_false_iff.mpr fun hit => Nat.not_le_of_lt lt ((cut b).mp hit)⟩

theorem first_hit (hit : miss M r q d b = true) : ∃ a, a ≤ b ∧ Begins M r q d a :=
  Choice.first_before hit

theorem begins_mono (le : i ≤ d) (x : Begins M r q i a) (y : Begins M r q d b) :
    a ≤ b :=
  (begins_iff.mp x b).mp (miss_down le ((begins_iff.mp y b).mpr (Nat.le_refl _)))

theorem begins_unique (x : Begins M r q d a) (y : Begins M r q d b) : a = b :=
  Choice.first_unique _ x y

theorem hits_iff_begins : Hits M r q ↔ ∀ d, ∃ a, Begins M r q d a :=
  ⟨fun hits d => (hits d).elim fun _ hit =>
    (first_hit hit).elim fun a first => ⟨a,first.2⟩,
   fun all d => (all d).elim fun a first => ⟨a,(begins_iff.mp first a).mpr (Nat.le_refl _)⟩⟩

end PNP.Pure.Tape.Slice

#print axioms PNP.Pure.Tape.Slice.tail_iff
#print axioms PNP.Pure.Tape.Slice.Shows.not_in_p_iff
#print axioms PNP.Pure.Tape.Slice.not_in_p_iff
#print axioms PNP.Pure.Tape.Slice.Shows.not_in_p_iff_double
#print axioms PNP.Pure.Tape.Slice.not_in_p_iff_double
#print axioms PNP.Pure.Tape.Slice.Shows.not_in_p_iff_tail
#print axioms PNP.Pure.Tape.Slice.Shows.excludes
#print axioms PNP.Pure.Tape.Slice.Hits.excludes
#print axioms PNP.Pure.Tape.Slice.simultaneous
#print axioms PNP.Pure.Tape.Slice.hits_iff_tails
#print axioms PNP.Pure.Tape.Slice.frame_tail
#print axioms PNP.Pure.Tape.Slice.short
#print axioms PNP.Pure.Tape.Slice.size_needed
#print axioms PNP.Pure.Tape.Slice.begins_iff
#print axioms PNP.Pure.Tape.Slice.first_hit
#print axioms PNP.Pure.Tape.Slice.begins_mono
#print axioms PNP.Pure.Tape.Slice.begins_unique
#print axioms PNP.Pure.Tape.Slice.hits_iff_begins
