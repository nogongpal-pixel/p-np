import PNP.PureSliceForce

/-!
# Finite Boolean tests of a common pair

The two words are held fixed during every roster test. A comparison
uses the state at the indicated clock, including on nonhalting runs.
-/

namespace PNP.Pure.Tape.Slice

open PNP.Pure.Tape.Window

variable {Q Γ : Type} {M : Machine Q Γ} {F : Family} {r s : Frame} {q : Nat → Nat}
  {n m k i : Nat} {x x' : Word n} {y y' : Word m}

theorem stream_same (hx : Same x' x) (le : i < n) :
    Lift.stream x' i = Lift.stream x i :=
  (Lift.in_word x' le).trans ((hx _).trans (Lift.in_word x le).symm)

theorem Prefix.transfer (pre : Prefix k x y) (hx : Same x' x) (hy : Same y' y) :
    Prefix k x' y' :=
  ⟨pre.1,pre.2.1,fun j le => (stream_same hx (Nat.lt_of_le_of_lt le pre.1)).trans
    ((pre.2.2 j le).trans (stream_same hy (Nat.lt_of_le_of_lt le pre.2.1)).symm)⟩

theorem Against.transfer (all : Against s x y) (hx : Same x' x) (hy : Same y' y) :
    Against s x' y' :=
  fun {_ _} N size => (state_same N hx _).trans ((all N size).trans (state_same N hy _).symm)

theorem Shows.same (h : Shows M r q F) (hx : Same x' x) : F n x' ↔ F n x :=
  (h n x').trans ((bit_congr (verify_same M r q hx)).trans (h n x).symm)

def prefixBit (k : Nat) (x : Word n) (y : Word m) :=
  (decide (k < n) && decide (k < m)) &&
    (window k).all (fun j => decide (Lift.stream x j = Lift.stream y j))

theorem prefixBit_iff (k : Nat) (x : Word n) (y : Word m) :
    prefixBit k x y = true ↔ Prefix k x y := by
  constructor
  · intro hit
    have parts := (and_bit _ _).mpr hit
    have lengths := (and_bit _ _).mpr parts.1
    exact ⟨(truth _).mp lengths.1,(truth _).mp lengths.2,fun j le =>
      (truth _).mp ((all_iff _ _).mp parts.2 j (window_mem le))⟩
  · intro pre
    exact (and_bit _ _).mp
      ⟨(and_bit _ _).mp ⟨(truth _).mpr pre.1,(truth _).mpr pre.2.1⟩,
        (all_iff _ _).mpr fun j mem => (truth _).mpr (pre.2.2 j (in_window mem))⟩

def equalBit (x : Word n) (y : Word m) (t : Uniform.Trial) :=
  @decide (Seen t x = Seen t y) (t.machine.stateEq _ _)

theorem trial_bits (x : Word n) (y : Word m) (ts : List Uniform.Trial) :
    ts.all (equalBit x y) = true ↔ ∀ t ∈ ts, Coincide t x y := by
  induction ts with
  | nil => exact ⟨fun _ _ bad => (nomatch bad),fun _ => rfl⟩
  | cons t ts ih =>
    apply (and_bit _ _).symm.trans
    constructor
    · intro bits u mem
      cases mem with
      | head => exact (@truth _ (t.machine.stateEq _ _)).mp bits.1
      | tail _ prev => exact ih.mp bits.2 u prev
    · intro all
      exact ⟨(@truth _ (t.machine.stateEq _ _)).mpr (all t (.head _)),
        ih.mpr fun u mem => all u (.tail _ mem)⟩

theorem has_probe {t : Uniform.Trial} (mem : t ∈ probes s) :
    ∃ e ∈ Roster.entries s.cap, t = asTrial e.machine s := by
  unfold probes at mem
  generalize Roster.entries s.cap = es at *
  induction es with
  | nil => exact nomatch mem
  | cons e es ih =>
    cases mem with
    | head => exact ⟨e,.head _,rfl⟩
    | tail _ prev => exact (ih prev).elim fun a ok => ⟨a,.tail _ ok.1,ok.2⟩

theorem probe_bits (s : Frame) (x : Word n) (y : Word m) :
    (probes s).all (equalBit x y) = true ↔ Against s x y := by
  apply (trial_bits _ _ _).trans
  refine ⟨probes_cover s,?_⟩
  intro all t mem
  obtain ⟨e,he,eq⟩ := has_probe mem
  subst t
  exact all e.machine (Roster.sound he)

def blocks (d : Nat) (x : Word n) (y : Word m) :=
  (window d).all (fun a => (probes (budget a)).all (equalBit x y))

theorem blocks_iff (d : Nat) (x : Word n) (y : Word m) :
    blocks d x y = true ↔ ∀ a, a ≤ d → Against (budget a) x y :=
  (all_iff _ _).trans
    ⟨fun all a le => (probe_bits _ _ _).mp (all a (window_mem le)),
     fun all a mem => (probe_bits _ _ _).mpr (all a (in_window mem))⟩

def dispute (M : Machine Q Γ) (r : Frame) (q : Nat → Nat)
    (d k : Nat) (x : Word n) (y : Word m) :=
  (verifyBit M r q n x && !verifyBit M r q m y) && (prefixBit k x y && blocks d x y)

theorem Shows.dispute_iff (h : Shows M r q F) (d k : Nat) (x : Word n) (y : Word m) :
    dispute M r q d k x y = true ↔ F n x ∧ ¬ F m y ∧ Prefix k x y ∧
      ∀ a, a ≤ d → Against (budget a) x y := by
  constructor
  · intro hit
    have bits := (and_bit _ _).mpr hit
    have labels := (and_bit _ _).mpr bits.1
    have checks := (and_bit _ _).mpr bits.2
    exact ⟨(h n x).mpr labels.1,fun pos => (invert_iff _).mp labels.2 ((h m y).mp pos),
      (prefixBit_iff _ _ _).mp checks.1,(blocks_iff _ _ _).mp checks.2⟩
  · rintro ⟨yes,no,pre,all⟩
    exact (and_bit _ _).mp
      ⟨(and_bit _ _).mp ⟨(h n x).mp yes,(invert_iff _).mpr fun pos => no ((h m y).mpr pos)⟩,
       (and_bit _ _).mp ⟨(prefixBit_iff _ _ _).mpr pre,(blocks_iff _ _ _).mpr all⟩⟩

end PNP.Pure.Tape.Slice

#print axioms PNP.Pure.Tape.Slice.stream_same
#print axioms PNP.Pure.Tape.Slice.Prefix.transfer
#print axioms PNP.Pure.Tape.Slice.Against.transfer
#print axioms PNP.Pure.Tape.Slice.Shows.same
#print axioms PNP.Pure.Tape.Slice.prefixBit_iff
#print axioms PNP.Pure.Tape.Slice.trial_bits
#print axioms PNP.Pure.Tape.Slice.has_probe
#print axioms PNP.Pure.Tape.Slice.probe_bits
#print axioms PNP.Pure.Tape.Slice.blocks_iff
#print axioms PNP.Pure.Tape.Slice.Shows.dispute_iff
