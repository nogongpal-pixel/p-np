import PNP.PureSliceTest

/-!
# A second monotone Boolean criterion using one pair

The clash bit requires two words with opposite target labels, a common
prefix through position d, and exactly the same observed state for every
candidate in every budget through d. It implies miss at the same budget.
The reverse transfer uses a larger budget fixed before the window.
-/

namespace PNP.Pure.Tape.Slice

open PNP.Pure.Tape.Window

variable {Q Γ : Type} {M : Machine Q Γ} {F : Family} {r : Frame} {q : Nat → Nat}
  {a b i j d k : Nat}

theorem represented_word (b : Nat) (g : Lookup.Labels) :
    hasOn b g = true ↔
      ∃ (n : Nat) (x : Word n), n ≤ b ∧ x ∈ words n ∧ g n x = true := by
  apply (any_iff _ _).trans
  constructor
  · rintro ⟨n,mem,hit⟩
    obtain ⟨x,hx,yes⟩ := (any_iff _ _).mp hit
    exact ⟨n,x,in_window mem,hx,yes⟩
  · rintro ⟨n,x,le,hx,yes⟩
    exact ⟨n,window_mem le,(any_iff _ _).mpr ⟨x,hx,yes⟩⟩

def clashAt (M : Machine Q Γ) (r : Frame) (q : Nat → Nat) (d k b : Nat) :=
  hasOn b fun _ x => hasOn b fun _ y => dispute M r q d k x y

def clash (M : Machine Q Γ) (r : Frame) (q : Nat → Nat) (d b : Nat) :=
  clashAt M r q d d b

theorem Shows.clashAt_iff (h : Shows M r q F) (d k b : Nat) :
    clashAt M r q d k b = true ↔ ThroughAt F d k b := by
  apply (represented_word b _).trans
  constructor
  · rintro ⟨n,x,hn,_,bit⟩
    obtain ⟨m,y,hm,_,yes⟩ := (represented_word b _).mp bit
    exact ⟨n,m,x,y,hn,hm,(h.dispute_iff d k x y).mp yes⟩
  · rintro ⟨n,m,x,y,hn,hm,yes,no,pre,all⟩
    obtain ⟨u,hu,hx⟩ := representatives x
    obtain ⟨v,hv,hy⟩ := representatives y
    refine ⟨n,u,hn,hu,(represented_word b _).mpr ⟨m,v,hm,hv,?_⟩⟩
    exact (h.dispute_iff d k u v).mpr
      ⟨(h.same hx).mpr yes,fun pos => no ((h.same hy).mp pos),pre.transfer hx hy,
        fun t le => Against.transfer (all t le) hx hy⟩

theorem Shows.clash_iff (h : Shows M r q F) (d b : Nat) :
    clash M r q d b = true ↔ ThroughAt F d d b :=
  h.clashAt_iff d d b

theorem clashAt_mono (lo : i ≤ d) (pre : j ≤ k) (hi : a ≤ b)
    (hit : clashAt M r q d k a = true) : clashAt M r q i j b = true :=
  have h := shows M r q
  (h.clashAt_iff _ _ _).mpr (((h.clashAt_iff _ _ _).mp hit).mono lo pre hi)

theorem clash_mono (lo : i ≤ d) (hi : a ≤ b)
    (hit : clash M r q d a = true) : clash M r q i b = true :=
  clashAt_mono lo lo hi hit

theorem clash_miss (hit : clash M r q d b = true) : miss M r q d b = true :=
  have h := shows M r q
  ((h.clash_iff _ _).mp hit).misses h

theorem clash_long (hit : clash M r q d b = true) : d < b :=
  (((shows M r q).clash_iff _ _).mp hit).long

theorem force_clash (M : Machine Q Γ) (r : Frame) (q : Nat → Nat) (d : Nat) :
    ∃ D, d ≤ D ∧ ∀ b, miss M r q D b = true → clash M r q d b = true :=
  have h := shows M r q
  (h.force d d).elim fun D ok =>
    ⟨D,ok.1,fun b hit => (h.clash_iff d b).mpr (ok.2 b hit)⟩

theorem hits_iff_clash : Hits M r q ↔ ∀ d, ∃ b, clash M r q d b = true :=
  ⟨fun hits d => (force_clash M r q d).elim fun D ok =>
    (hits D).elim fun b hit => ⟨b,ok.2 b hit⟩,
   fun all d => (all d).elim fun b hit => ⟨b,clash_miss hit⟩⟩

theorem Shows.not_in_p_iff_clash (h : Shows M r q F) :
    ¬ InP F ↔ ∀ d, ¬ ¬ ∃ b, clash M r q d b = true :=
  h.not_in_p_iff_double.trans
    ⟨fun all d no => (force_clash M r q d).elim fun D ok =>
      all D fun w => w.elim fun b hit => no ⟨b,ok.2 b hit⟩,
     fun all d no => all d fun w => w.elim fun b hit => no ⟨b,clash_miss hit⟩⟩

theorem simultaneous_clash (hits : Hits M r q) (d : Nat) :
    ∃ a, d < a ∧ ∀ i, i ≤ d → ∀ b, a ≤ b →
      clash M r q i b = true ∧ miss M r q i b = true :=
  (hits_iff_clash.mp hits d).elim fun a hit =>
    ⟨a,clash_long hit,fun _ lo _ hi =>
      ⟨clash_mono lo hi hit,miss_mono lo hi (clash_miss hit)⟩⟩

end PNP.Pure.Tape.Slice

#print axioms PNP.Pure.Tape.Slice.represented_word
#print axioms PNP.Pure.Tape.Slice.Shows.clashAt_iff
#print axioms PNP.Pure.Tape.Slice.Shows.clash_iff
#print axioms PNP.Pure.Tape.Slice.clashAt_mono
#print axioms PNP.Pure.Tape.Slice.clash_mono
#print axioms PNP.Pure.Tape.Slice.clash_miss
#print axioms PNP.Pure.Tape.Slice.clash_long
#print axioms PNP.Pure.Tape.Slice.force_clash
#print axioms PNP.Pure.Tape.Slice.hits_iff_clash
#print axioms PNP.Pure.Tape.Slice.Shows.not_in_p_iff_clash
#print axioms PNP.Pure.Tape.Slice.simultaneous_clash
