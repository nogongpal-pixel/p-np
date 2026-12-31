import PNP.PureSliceProductRun
import PNP.PureClockClosure

/-!
# One terminal state refining a finite list of observations

The individual trials can have different polynomial clocks. A clock
observation need not be a halted state. The event that a given state
was observed is in P by total clock simulation. Combine the finitely
many events into a single machine that does halt at its own clock.
-/

namespace PNP.Pure.Tape.Slice

variable {n m : Nat}

def Seen (t : Uniform.Trial) (x : Word n) := (t.machine.after x (t.time n)).state

def Coincide (t : Uniform.Trial) (x : Word n) (y : Word m) := Seen t x = Seen t y

def Settled (t : Uniform.Trial) := Uniform.Stops t.machine t.time

def joint (a b : Uniform.Trial) : Uniform.Trial :=
  ⟨_,_,Product.machine a.machine b.machine,_,
    (Product.overhead_poly a.bound).add b.bound⟩

theorem joint_state {a b : Uniform.Trial} (ha : Settled a) (hb : Settled b) (x : Word n) :
    Seen (joint a b) x = Product.last (Seen a x) (Seen b x) :=
  Product.terminal a.machine b.machine x (ha n x) (hb n x)

theorem joint_stops {a b : Uniform.Trial} (ha : Settled a) (hb : Settled b) :
    Settled (joint a b) :=
  fun n x => (congrArg (joint a b).machine.halted (joint_state ha hb x)).trans (hb n x)

theorem joint_both {a b : Uniform.Trial} (ha : Settled a) (hb : Settled b)
    {x : Word n} {y : Word m} (eq : Coincide (joint a b) x y) :
    Coincide a x y ∧ Coincide b x y :=
  Product.last_inj ((joint_state ha hb x).symm.trans (eq.trans (joint_state ha hb y)))

def idle : Uniform.Trial :=
  ⟨_,_,Lookup.machine (fun _ _ => false) 0,_,Poly.variableN.add (.constant 1)⟩

theorem idle_stops : Settled idle :=
  fun _ x => (Lookup.exact_time (fun _ _ => false) 0 x).2

theorem observation_in_p (t : Uniform.Trial) (u : t.Q) :
    InP (fun _ x => Seen t x = u) := by
  let label := fun v => @decide (v = u) (t.machine.stateEq _ _)
  have check := Transfer.clocked ({t.machine with accept := label} : Machine t.Q t.Γ) t.bound
  apply Transfer.change_family check
  intro n x
  exact (@truth _ (t.machine.stateEq _ _)).symm.trans
    (bit_congr (congrArg label
      (congrArg Config.state (Uniform.relabel t.machine label x (t.time n)))).symm)

/-- Preserve observations from a finite list of state names. -/
theorem refine_names (t : Uniform.Trial) (names : List t.Q) :
    ∃ a, Settled a ∧ ∀ n m (x : Word n) (y : Word m), Coincide a x y →
      ∀ u ∈ names, Seen t x = u → Seen t y = u := by
  induction names with
  | nil => exact ⟨idle,idle_stops,fun _ _ _ _ _ _ bad => nomatch bad⟩
  | cons u names ih =>
    obtain ⟨a,ha,prev⟩ := ih
    obtain ⟨Q,Γ,M,p,poly,dec⟩ := observation_in_p t u
    let b : Uniform.Trial := ⟨Q,Γ,M,p,poly⟩
    have hb : Settled b := fun n x => (dec n x).1
    refine ⟨joint a b,joint_stops ha hb,?_⟩
    intro n m x y eq v mem
    have both := joint_both ha hb eq
    cases mem with
    | head =>
      exact fun yes => (dec m y).2.mpr
        ((congrArg M.accept both.2).symm.trans ((dec n x).2.mp yes))
    | tail _ rest => exact prev n m x y both.1 v rest

theorem refine_one (t : Uniform.Trial) :
    ∃ a, Settled a ∧ ∀ n m (x : Word n) (y : Word m), Coincide a x y → Coincide t x y :=
  (refine_names t t.machine.states).elim fun a ok =>
    ⟨a,ok.1,fun n m x y eq =>
      (ok.2 n m x y eq _ (t.machine.allStates (Seen t x)) rfl).symm⟩

theorem refine_list (trials : List Uniform.Trial) :
    ∃ a, Settled a ∧ ∀ n m (x : Word n) (y : Word m), Coincide a x y →
      ∀ t ∈ trials, Coincide t x y := by
  induction trials with
  | nil => exact ⟨idle,idle_stops,fun _ _ _ _ _ _ bad => nomatch bad⟩
  | cons t trials ih =>
    obtain ⟨a,ha,one⟩ := refine_one t
    obtain ⟨b,hb,many⟩ := ih
    refine ⟨joint a b,joint_stops ha hb,?_⟩
    intro n m x y eq z mem
    have both := joint_both ha hb eq
    cases mem with
    | head => exact one n m x y both.1
    | tail _ rest => exact many n m x y both.2 z rest

end PNP.Pure.Tape.Slice

#print axioms PNP.Pure.Tape.Slice.joint_state
#print axioms PNP.Pure.Tape.Slice.joint_stops
#print axioms PNP.Pure.Tape.Slice.joint_both
#print axioms PNP.Pure.Tape.Slice.idle_stops
#print axioms PNP.Pure.Tape.Slice.observation_in_p
#print axioms PNP.Pure.Tape.Slice.refine_names
#print axioms PNP.Pure.Tape.Slice.refine_one
#print axioms PNP.Pure.Tape.Slice.refine_list
