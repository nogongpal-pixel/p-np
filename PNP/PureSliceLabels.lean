import PNP.PureSliceBit

/-!
# A constructive finite-state readout

Mark a state if a positive word in the window reaches it at the given
clock. A negative word reaching a marked state supplies a collision.
Otherwise these marks are an exact readout on the entire window.
The two words in a collision need not have the same length.
-/

namespace PNP.Pure.Tape.Slice

open PNP.Pure.Tape.Window

variable {Q Γ S Δ : Type} {F : Family} {M : Machine Q Γ}
  {r : Frame} {q : Nat → Nat} {n : Nat}

def Timeout (N : Machine S Δ) (s : Frame) (b : Nat) :=
  ∃ (n : Nat) (x : Word n), n ≤ b ∧ N.halted (N.after x (s.time n)).state ≠ true

def PairAt (F : Family) (N : Machine S Δ) (s : Frame) (b : Nat) :=
  ∃ (n m : Nat) (x : Word n) (y : Word m), n ≤ b ∧ m ≤ b ∧ F n x ∧ ¬ F m y ∧
    (N.after x (s.time n)).state = (N.after y (s.time m)).state

theorem state_same (N : Machine S Δ) {x y : Word n} (eq : Same x y) (t : Nat) :
    (N.after x t).state = (N.after y t).state :=
  @Roster.address_injective S N.stateEq _ _ N.states (N.allStates _) (N.allStates _)
    ((Index.run_matches N x t).1.symm.trans <|
      (Index.after_same (Index.describe N) eq t).1.trans (Index.run_matches N y t).1)

def hasOn (b : Nat) (g : Lookup.Labels) :=
  Pure.any (fun n => Pure.any (g n) (words n)) (window b)

theorem hasOn_iff (b : Nat) {g : Lookup.Labels} (same : Lookup.Respects g) :
    hasOn b g = true ↔ ∃ (n : Nat) (x : Word n), n ≤ b ∧ g n x = true := by
  apply (any_iff _ _).trans
  constructor
  · intro hit
    obtain ⟨n,mem,one⟩ := hit
    obtain ⟨x,_,yes⟩ := (any_iff _ _).mp one
    exact ⟨n,x,in_window mem,yes⟩
  · intro hit
    obtain ⟨n,x,le,yes⟩ := hit
    obtain ⟨y,mem,eq⟩ := representatives x
    exact ⟨n,window_mem le,(any_iff _ _).mpr ⟨y,mem,(same n y x eq).trans yes⟩⟩

theorem timeout_or_stop (N : Machine S Δ) (s : Frame) (b : Nat) :
    Timeout N s b ∨ Window.Stops N s b := by
  let late : Lookup.Labels := fun n x => !N.halted (N.after x (s.time n)).state
  have same : Lookup.Respects late := fun _ _ _ eq => congrArg (!·) (halted_same N eq _)
  if hit : hasOn b late = true then
    obtain ⟨n,x,le,yes⟩ := (hasOn_iff b same).mp hit
    exact .inl ⟨n,x,le,(invert_iff _).mp yes⟩
  else
    exact .inr fun n le x => (Choice.not_false _).mp (Bool.eq_false_iff.mpr fun miss =>
      hit ((hasOn_iff b same).mpr ⟨n,x,le,miss⟩))

def mark (M : Machine Q Γ) (r : Frame) (q : Nat → Nat)
    (N : Machine S Δ) (s : Frame) (b : Nat) (u : S) :=
  hasOn b fun n x => verifyBit M r q n x &&
    @decide ((N.after x (s.time n)).state = u) (N.stateEq _ _)

theorem Shows.mark_iff (h : Shows M r q F) (N : Machine S Δ) (s : Frame)
    (b : Nat) (u : S) :
    mark M r q N s b u = true ↔
      ∃ (n : Nat) (x : Word n), n ≤ b ∧ F n x ∧ (N.after x (s.time n)).state = u := by
  let g : Lookup.Labels := fun n x => verifyBit M r q n x &&
    @decide ((N.after x (s.time n)).state = u) (N.stateEq _ _)
  have same : Lookup.Respects g := by
    intro n x y eq
    unfold g
    rw [verify_same M r q eq, state_same N eq]
  apply (hasOn_iff b same).trans
  constructor
  · intro hit
    obtain ⟨n,x,le,yes⟩ := hit
    have bits := (and_bit _ _).mpr yes
    exact ⟨n,x,le,(h n x).mpr bits.1,(@truth _ (N.stateEq _ _)).mp bits.2⟩
  · intro hit
    obtain ⟨n,x,le,yes,eq⟩ := hit
    exact ⟨n,x,le,(and_bit _ _).mp ⟨(h n x).mp yes,(@truth _ (N.stateEq _ _)).mpr eq⟩⟩

theorem Shows.pair_or_read (h : Shows M r q F) (N : Machine S Δ) (s : Frame) (b : Nat) :
    PairAt F N s b ∨ ∀ n, n ≤ b → ∀ x : Word n,
      F n x ↔ mark M r q N s b (N.after x (s.time n)).state = true := by
  let mixed : Lookup.Labels := fun n x =>
    (!verifyBit M r q n x) && mark M r q N s b (N.after x (s.time n)).state
  have same : Lookup.Respects mixed := by
    intro n x y eq
    unfold mixed
    rw [verify_same M r q eq, state_same N eq]
  if hit : hasOn b mixed = true then
    obtain ⟨m,y,hm,bad⟩ := (hasOn_iff b same).mp hit
    have bits := (and_bit _ _).mpr bad
    have no : ¬ F m y := fun yes => (invert_iff _).mp bits.1 ((h m y).mp yes)
    obtain ⟨n,x,hn,yes,eq⟩ := (h.mark_iff N s b _).mp bits.2
    exact .inl ⟨n,m,x,y,hn,hm,yes,no,eq⟩
  else
    right
    intro n le x
    exact ⟨fun yes => (h.mark_iff N s b _).mpr ⟨n,x,le,yes,rfl⟩,fun marked =>
      (h n x).mpr ((Choice.not_false _).mp (Bool.eq_false_iff.mpr fun no =>
        hit ((hasOn_iff b same).mpr ⟨n,x,le,(and_bit _ _).mp ⟨no,marked⟩⟩)))⟩

end PNP.Pure.Tape.Slice

#print axioms PNP.Pure.Tape.Slice.state_same
#print axioms PNP.Pure.Tape.Slice.hasOn_iff
#print axioms PNP.Pure.Tape.Slice.timeout_or_stop
#print axioms PNP.Pure.Tape.Slice.Shows.mark_iff
#print axioms PNP.Pure.Tape.Slice.Shows.pair_or_read
