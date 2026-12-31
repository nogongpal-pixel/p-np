import PNP.PureSliceLabels

/-!
# Exact obstructions on a single window

For each candidate, either some input misses the time bound, or every
input in the window halts and two opposite labels reach the same final
state. This is an actual disjunction on a finite window. A companion
criterion drops the halting requirement from the candidate class.
-/

namespace PNP.Pure.Tape.Slice

open PNP.Pure.Tape.Window

variable {Q Γ S Δ : Type} {F : Family} {M : Machine Q Γ} {N : Machine S Δ}
  {r s : Frame} {q : Nat → Nat} {a b : Nat}

def asTrial (N : Machine S Δ) (s : Frame) : Uniform.Trial :=
  ⟨S,Δ,N,s.time,s.bound⟩

def Failure (F : Family) (N : Machine S Δ) (s : Frame) (b : Nat) :=
  Timeout N s b ∨ (Window.Stops N s b ∧ PairAt F N s b)

def RawFit (s : Frame) (b : Nat) (F : Family) :=
  ∃ (S Δ : Type) (N : Machine S Δ), Window.Within N s ∧ Window.Decides N s b F

theorem failure_iff : Failure F N s b ↔ Uniform.Fails F (asTrial N s) b :=
  ⟨fun bad => bad.elim Or.inl (fun h => .inr h.2),
   fun bad => bad.elim Or.inl (fun pair =>
     (timeout_or_stop N s b).elim Or.inl (fun ok => .inr ⟨ok,pair⟩))⟩

theorem PairAt.more (pair : PairAt F N s a) (le : a ≤ b) : PairAt F N s b := by
  obtain ⟨n,m,x,y,hn,hm,yes,no,eq⟩ := pair
  exact ⟨n,m,x,y,Nat.le_trans hn le,Nat.le_trans hm le,yes,no,eq⟩

theorem PairAt.excludes (pair : PairAt F N s b) : ¬ Window.Decides N s b F := by
  intro ok
  obtain ⟨n,m,x,y,hn,hm,yes,no,eq⟩ := pair
  exact no ((ok m hm y).mpr ((congrArg N.accept eq).symm.trans ((ok n hn x).mp yes)))

theorem Failure.excludes (bad : Failure F N s b) (stop : Window.Stops N s b) :
    ¬ Window.Decides N s b F :=
  bad.elim (fun late => late.elim fun n hn => hn.elim fun x hx =>
    (hx.2 (stop n hx.1 x)).elim) fun pair => pair.2.excludes

theorem relabel_stops (ok : Window.Stops N s b) (a : S → Bool) :
    Window.Stops ({N with accept := a} : Machine S Δ) s b :=
  fun n le x => (congrArg N.halted (congrArg Config.state
    (Uniform.relabel N a x (s.time n)))).trans (ok n le x)

theorem Shows.pair_or_relabel (h : Shows M r q F) (N : Machine S Δ) (s : Frame) (b : Nat) :
    PairAt F N s b ∨
      ∃ a : S → Bool, Window.Decides ({N with accept := a} : Machine S Δ) s b F :=
  (h.pair_or_read N s b).elim Or.inl fun read =>
    let a := mark M r q N s b
    .inr ⟨a,fun n le x => (read n le x).trans
      (bit_congr (congrArg a (congrArg Config.state (Uniform.relabel N a x (s.time n)))).symm)⟩

theorem Shows.no_raw_iff (h : Shows M r q F) (s : Frame) (b : Nat) :
    (¬ RawFit s b F) ↔
      ∀ {S Δ : Type} (N : Machine S Δ), Window.Within N s → PairAt F N s b := by
  constructor
  · intro no S Δ N size
    exact (h.pair_or_relabel N s b).elim id fun fit =>
      fit.elim fun a ok => (no ⟨S,Δ,{N with accept := a},size,ok⟩).elim
  · intro fail fit
    obtain ⟨S,Δ,N,size,ok⟩ := fit
    exact (fail N size).excludes ok

theorem Shows.no_fit_iff (h : Shows M r q F) (s : Frame) (b : Nat) :
    (¬ DFit s b F) ↔
      ∀ {S Δ : Type} (N : Machine S Δ), Window.Within N s → Failure F N s b := by
  constructor
  · intro no S Δ N size
    apply (timeout_or_stop N s b).elim Or.inl
    intro stop
    exact .inr ⟨stop,(h.pair_or_relabel N s b).elim id fun fit =>
      fit.elim fun a ok =>
        (no ⟨S,Δ,{N with accept := a},size,relabel_stops stop a,ok⟩).elim⟩
  · intro fail fit
    obtain ⟨S,Δ,N,size,stop,ok⟩ := fit
    exact (fail N size).excludes stop ok

theorem Shows.missAt_iff_failures (h : Shows M r q F) (s : Frame) (b : Nat) :
    missAt M r q s b = true ↔
      ∀ {S Δ : Type} (N : Machine S Δ), Window.Within N s → Failure F N s b :=
  (h.missAt_iff s b).trans (h.no_fit_iff s b)

theorem Shows.miss_iff_failures (h : Shows M r q F) (d b : Nat) :
    miss M r q d b = true ↔
      ∀ {S Δ : Type} (N : Machine S Δ), Window.Within N (budget d) →
        Timeout N (budget d) b ∨
          (Window.Stops N (budget d) b ∧ PairAt F N (budget d) b) :=
  h.missAt_iff_failures _ _

theorem Shows.missAt_iff_fails (h : Shows M r q F) (s : Frame) (b : Nat) :
    missAt M r q s b = true ↔
      ∀ {S Δ : Type} (N : Machine S Δ), Window.Within N s →
        Uniform.Fails F (asTrial N s) b :=
  (h.missAt_iff_failures s b).trans
    ⟨fun all _ _ N size => failure_iff.mp (all N size),
     fun all _ _ N size => failure_iff.mpr (all N size)⟩

theorem miss_iff_failures (M : Machine Q Γ) (r : Frame) (q : Nat → Nat) (d b : Nat) :
    miss M r q d b = true ↔
      ∀ {S Δ : Type} (N : Machine S Δ), Window.Within N (budget d) →
        Timeout N (budget d) b ∨
          (Window.Stops N (budget d) b ∧ PairAt (language M r q) N (budget d) b) :=
  (shows M r q).miss_iff_failures d b

end PNP.Pure.Tape.Slice

#print axioms PNP.Pure.Tape.Slice.failure_iff
#print axioms PNP.Pure.Tape.Slice.PairAt.more
#print axioms PNP.Pure.Tape.Slice.PairAt.excludes
#print axioms PNP.Pure.Tape.Slice.Failure.excludes
#print axioms PNP.Pure.Tape.Slice.relabel_stops
#print axioms PNP.Pure.Tape.Slice.Shows.pair_or_relabel
#print axioms PNP.Pure.Tape.Slice.Shows.no_raw_iff
#print axioms PNP.Pure.Tape.Slice.Shows.no_fit_iff
#print axioms PNP.Pure.Tape.Slice.Shows.missAt_iff_failures
#print axioms PNP.Pure.Tape.Slice.Shows.miss_iff_failures
#print axioms PNP.Pure.Tape.Slice.Shows.missAt_iff_fails
#print axioms PNP.Pure.Tape.Slice.miss_iff_failures
