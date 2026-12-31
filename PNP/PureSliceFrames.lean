import PNP.PureSliceCommon

/-!
# A common pair for whole decider frames

The copied machine has an injective state encoding on actual states.
Consequently a common state collision for its finite roster implies a
common state collision for every original machine in the frame, even
if the clock observes that machine before it has stopped.
-/

namespace PNP.Pure.Tape.Slice

open PNP.Pure.Tape.Window

variable {Q Γ : Type} {M : Machine Q Γ} {F : Family} {r : Frame} {q : Nat → Nat}
  {n m k d : Nat} {x : Word n} {y : Word m}

def Against (s : Frame) (x : Word n) (y : Word m) :=
  ∀ {S Δ : Type} (N : Machine S Δ), Window.Within N s →
    (N.after x (s.time n)).state = (N.after y (s.time m)).state

def probes (s : Frame) : List Uniform.Trial :=
  (Roster.entries s.cap).map (fun e => asTrial e.machine s)

def bundle : List Frame → List Uniform.Trial
  | [] => []
  | s::ss => probes s ++ bundle ss

theorem probe_mem (s : Frame) {e : Roster.Entry} (mem : e ∈ Roster.entries s.cap) :
    asTrial e.machine s ∈ probes s := by
  unfold probes
  generalize Roster.entries s.cap = es at *
  induction mem with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

theorem probes_cover (s : Frame) (all : ∀ t ∈ probes s, Coincide t x y) :
    Against s x y := by
  intro S Δ N size
  have mem := probe_mem s (Roster.represented N size.1 size.2)
  have eq := all _ mem
  have left := (Roster.copy_run N size.1 size.2 x (s.time n)).1
  have right := (Roster.copy_run N size.1 size.2 y (s.time m)).1
  have index := congrArg Fin.val (left.symm.trans (eq.trans right))
  exact @Roster.address_injective S N.stateEq _ _ N.states (N.allStates _) (N.allStates _) index

theorem bundle_covers (ss : List Frame) (all : ∀ t ∈ bundle ss, Coincide t x y) :
    ∀ s ∈ ss, Against s x y := by
  induction ss with
  | nil => exact fun _ bad => nomatch bad
  | cons s ss ih =>
    intro a mem
    cases mem with
    | head => exact probes_cover s (fun t h => all t (List.mem_append_left _ h))
    | tail _ h => exact ih (fun t e => all t (List.mem_append_right _ e)) a h

def PairForFrames (F : Family) (ss : List Frame) (k : Nat) :=
  ∃ (n m : Nat) (x : Word n) (y : Word m), F n x ∧ ¬ F m y ∧ Prefix k x y ∧
    ∀ s ∈ ss, Against s x y

def PairThrough (F : Family) (d k : Nat) :=
  ∃ (n m : Nat) (x : Word n) (y : Word m), F n x ∧ ¬ F m y ∧ Prefix k x y ∧
    ∀ i, i ≤ d → Against (budget i) x y

theorem PairFor.frames {ss : List Frame} (pair : PairFor F (bundle ss) k) :
    PairForFrames F ss k := by
  obtain ⟨n,m,x,y,yes,no,pre,all⟩ := pair
  exact ⟨n,m,x,y,yes,no,pre,bundle_covers ss all⟩

theorem PairForFrames.budgets (pair : PairForFrames F ((window d).map budget) k) :
    PairThrough F d k := by
  obtain ⟨n,m,x,y,yes,no,pre,all⟩ := pair
  exact ⟨n,m,x,y,yes,no,pre,fun i le => all (budget i) (mapped_mem budget (window_mem le))⟩

theorem PairThrough.tail (pair : PairThrough F d k) (h : Shows M r q F) :
    ∃ a, k < a ∧ Tail M r q d a := by
  obtain ⟨n,m,x,y,yes,no,pre,all⟩ := pair
  refine ⟨n+m,Nat.lt_add_right m pre.1,?_⟩
  intro i low b le
  apply (h.miss_iff i b).mpr
  rintro ⟨S,Δ,N,size,_,ok⟩
  have hn := Nat.le_trans (Nat.le_add_right n m) le
  have hm := Nat.le_trans (Nat.le_add_left m n) le
  have equal := all i low N size
  exact no ((ok m hm y).mpr ((congrArg N.accept equal).symm.trans ((ok n hn x).mp yes)))

theorem Shows.hits_iff_through (h : Shows M r q F) :
    Hits M r q ↔ ∀ d k, PairThrough F d k := by
  constructor
  · intro hits d k
    exact ((h.hits_iff_common.mp hits (bundle ((window d).map budget)) k).frames).budgets
  · intro all d
    obtain ⟨a,_,tail⟩ := (all d d).tail h
    exact ⟨a,tail_iff.mp tail⟩

theorem Shows.not_in_p_iff_through (h : Shows M r q F) :
    ¬ InP F ↔ ∀ d k, ¬ ¬ PairThrough F d k := by
  constructor
  · intro hard d k no
    exact h.not_in_p_iff_common.mp hard (bundle ((window d).map budget)) k
      fun pair => no (pair.frames.budgets)
  · intro all
    apply h.not_in_p_iff_tail.mpr
    intro d no
    exact all d d fun pair => (pair.tail h).elim fun a ok => no ⟨a,ok.2⟩

end PNP.Pure.Tape.Slice

#print axioms PNP.Pure.Tape.Slice.probe_mem
#print axioms PNP.Pure.Tape.Slice.probes_cover
#print axioms PNP.Pure.Tape.Slice.bundle_covers
#print axioms PNP.Pure.Tape.Slice.PairFor.frames
#print axioms PNP.Pure.Tape.Slice.PairForFrames.budgets
#print axioms PNP.Pure.Tape.Slice.PairThrough.tail
#print axioms PNP.Pure.Tape.Slice.Shows.hits_iff_through
#print axioms PNP.Pure.Tape.Slice.Shows.not_in_p_iff_through
