import PNP.PureSliceTail
import PNP.PureSliceStates

/-!
# One fixed target and positive finite failures

The statements in this module start with actual witnesses. Arbitrary
polynomial clocks are allowed in the trial list. The common window
depends on the list and each offending input may depend on the trial.
-/

namespace PNP.Pure.Tape.Slice

open PNP.Pure.Tape.Window

variable {Q Γ : Type} {M : Machine Q Γ} {F G : Family} {r : Frame} {q : Nat → Nat}

def trialFrame (t : Uniform.Trial) : Frame :=
  ⟨t.machine.states.length+t.machine.symbols.length,t.time,t.bound⟩

theorem trial_size (t : Uniform.Trial) : Window.Within t.machine (trialFrame t) :=
  ⟨Nat.le_add_right _ _,Nat.le_add_left _ _⟩

def EachFailure (F : Family) :=
  ∀ t : Uniform.Trial, ∃ b, Uniform.Fails F t b

def FiniteFailures (F : Family) :=
  ∀ trials : List Uniform.Trial, ∃ b, ∀ t ∈ trials, Uniform.Fails F t b

def TerminalPairs (F : Family) :=
  ∀ {S Δ : Type} (N : Machine S Δ) (p : Nat → Nat), Poly p →
    Uniform.Stops N p → Uniform.Ambiguous F N p

def Apart (F G : Family) :=
  ∃ (n : Nat) (x : Word n), (F n x ∧ ¬ G n x) ∨ (¬ F n x ∧ G n x)

def Separated (F : Family) := ∀ G : Family, InP G → Apart F G

theorem Shows.each_failure (h : Shows M r q F) (hits : Hits M r q) : EachFailure F :=
  fun t => (frame_tail hits (trialFrame t)).elim fun a all =>
    have self : Below (trialFrame t) (trialFrame t) := ⟨Nat.le_refl _,fun _ => Nat.le_refl _⟩
    ⟨a,(h.missAt_iff_fails _ a).mp (all _ self a (Nat.le_refl _))
      t.machine (trial_size t)⟩

theorem each_iff_finite : EachFailure F ↔ FiniteFailures F :=
  ⟨fun each trials => Choice.common_bound trials (Uniform.Fails F)
    (fun _ _ _ le bad => Uniform.more bad le) (fun t _ => each t),
   fun all t => (all [t]).elim fun b fail => ⟨b,fail t (.head _)⟩⟩

theorem finite_iff_tail : FiniteFailures F ↔
    ∀ trials : List Uniform.Trial, ∃ a, ∀ b, a ≤ b → ∀ t ∈ trials, Uniform.Fails F t b :=
  ⟨fun all trials => (all trials).elim fun a fail =>
    ⟨a,fun _ le t mem => Uniform.more (fail t mem) le⟩,
   fun all trials => (all trials).elim fun a fail => ⟨a,fail a (Nat.le_refl _)⟩⟩

theorem EachFailure.terminal (each : EachFailure F) : TerminalPairs F := by
  intro S Δ N p poly stop
  obtain ⟨_,bad⟩ := each ⟨S,Δ,N,p,poly⟩
  rcases bad with ⟨n,x,_,late⟩ | ⟨n,m,x,y,_,_,pair⟩
  · exact (late (stop n x)).elim
  · exact ⟨n,m,x,y,pair⟩

theorem TerminalPairs.separated (pairs : TerminalPairs F) : Separated F := by
  intro G check
  obtain ⟨S,Δ,N,p,poly,ok⟩ := check
  obtain ⟨n,m,x,y,yes,no,eq⟩ := pairs N p poly (fun i w => (ok i w).1)
  if pos : N.result x (p n) = true then
    exact ⟨m,y,.inr ⟨no,(ok m y).2.mpr ((congrArg N.accept eq).symm.trans pos)⟩⟩
  else
    exact ⟨n,x,.inl ⟨yes,fun good => pos ((ok n x).2.mp good)⟩⟩

/-- A disagreement with one clocked readout excludes its table on
all windows from the length of the disagreement onward. -/
theorem Separated.excludes_readout (apart : Separated F) (s : Frame) (e : Roster.Entry) :
    ∃ b, ¬ Window.Decides e.machine s b F := by
  obtain ⟨n,x,bad⟩ := apart _ (Transfer.clocked e.machine s.bound)
  exact ⟨n,fun ok =>
    have agree := ok n (Nat.le_refl _) x
    bad.elim (fun h => h.2 (agree.mp h.1)) (fun h => h.1 (agree.mpr h.2))⟩

/-- The roster is only for the competing deciders. The target is fixed.
Even the readout of a machine still running at the clock is covered. -/
theorem Separated.raw (apart : Separated F) (s : Frame) : ∃ b, ¬ RawFit s b F := by
  let loss := fun (e : Roster.Entry) b => ¬ Window.Decides e.machine s b F
  have up : ∀ e {a b : Nat}, a ≤ b → loss e a → loss e b :=
    fun _ _ _ le no ok => no fun n low => ok n (Nat.le_trans low le)
  obtain ⟨b,all⟩ := Choice.common_bound (Roster.entries s.cap) loss up
    (fun e _ => apart.excludes_readout s e)
  refine ⟨b,?_⟩
  intro fit
  obtain ⟨S,Δ,N,size,ok⟩ := fit
  obtain ⟨e,mem,same⟩ := Roster.complete N size.1 size.2
  exact all e mem fun n le x =>
    (ok n le x).trans (bit_congr (same n x (s.time n)).2.symm)

theorem Shows.hits_of_separated (h : Shows M r q F) (apart : Separated F) :
    Hits M r q :=
  fun d => (apart.raw (budget d)).elim fun b no =>
    ⟨b,(h.miss_iff d b).mpr fun fit =>
      fit.elim fun S rest => rest.elim fun Δ rest => rest.elim fun N ok =>
        no ⟨S,Δ,N,ok.1,ok.2.2⟩⟩

theorem Shows.hits_iff_each (h : Shows M r q F) : Hits M r q ↔ EachFailure F :=
  ⟨h.each_failure,fun each => h.hits_of_separated (TerminalPairs.separated each.terminal)⟩

theorem Shows.hits_iff_finite (h : Shows M r q F) : Hits M r q ↔ FiniteFailures F :=
  h.hits_iff_each.trans each_iff_finite

theorem Shows.hits_iff_terminal (h : Shows M r q F) : Hits M r q ↔ TerminalPairs F :=
  ⟨fun hits => (h.each_failure hits).terminal,fun pairs => h.hits_of_separated pairs.separated⟩

theorem Shows.hits_iff_separated (h : Shows M r q F) : Hits M r q ↔ Separated F :=
  ⟨fun hits => TerminalPairs.separated (h.each_failure hits).terminal,h.hits_of_separated⟩

end PNP.Pure.Tape.Slice

#print axioms PNP.Pure.Tape.Slice.trial_size
#print axioms PNP.Pure.Tape.Slice.Shows.each_failure
#print axioms PNP.Pure.Tape.Slice.each_iff_finite
#print axioms PNP.Pure.Tape.Slice.finite_iff_tail
#print axioms PNP.Pure.Tape.Slice.EachFailure.terminal
#print axioms PNP.Pure.Tape.Slice.TerminalPairs.separated
#print axioms PNP.Pure.Tape.Slice.Separated.excludes_readout
#print axioms PNP.Pure.Tape.Slice.Separated.raw
#print axioms PNP.Pure.Tape.Slice.Shows.hits_of_separated
#print axioms PNP.Pure.Tape.Slice.Shows.hits_iff_each
#print axioms PNP.Pure.Tape.Slice.Shows.hits_iff_finite
#print axioms PNP.Pure.Tape.Slice.Shows.hits_iff_terminal
#print axioms PNP.Pure.Tape.Slice.Shows.hits_iff_separated
