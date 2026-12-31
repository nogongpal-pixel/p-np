import PNP.PureAntiLaunch

/-!
# A representation barrier for short invariants

Any polynomial-time language has a polynomial-time implementation with
no such invariant on any sufficiently long input. The proof uses only
the preliminary behavior of the implementation. Correctness of a
particular implementation does not make this behavior disappear.
-/

namespace PNP.Pure.Tape.TraceBound.Anti.Wrap

variable {Q Γ : Type} (M : Machine Q Γ) {n R k : Nat}
  {c d : Probe.Cfg} {v w : Wide Q Γ}

theorem changed_shadow (a : Shadow c v) (b : Shadow d w) (i : Nat) :
    Shadow (replaceCell c i (d.cells i)) (replaceCell v i (w.cells i)) := by
  refine ⟨a.1,a.2.1,?_⟩
  intro j
  unfold replaceCell
  dsimp only
  if eq : j = i then
    rw [ite_eq_left eq,ite_eq_left eq]
    exact b.2.2 i
  else
    rw [ite_eq_right eq,ite_eq_right eq]
    exact a.2.2 j

def Sample (n : Nat) (a : Probe.Tag) (v : Wide Q Γ) :=
  ∃ c, Probe.sample n a c ∧ Shadow c v

theorem seen (x : Word n) (room : k+2 ≤ n) (a : Probe.Tag) (mem : a ∈ Probe.tags k) :
    ∃ t, Sample n a ((machine M).after x t) := by
  obtain ⟨t,mark⟩ := Probe.seen_all x room a mem
  have live : (Probe.machine.after x t).state ≠ .stop :=
    fun eq => Probe.State.noConfusion (mark.1.1.symm.trans eq)
  exact ⟨t,_,mark,(shadow_at M live).1⟩

theorem apart (a b : Probe.Tag) (v w : Wide Q Γ) (first : Sample n a v) (second : Sample n b w) :
    a = b ∨ Clash (machine M) v w := by
  if eq : a = b then
    exact .inl eq
  else
    obtain ⟨c,one,u⟩ := first
    obtain ⟨d,two,y⟩ := second
    have bad := Probe.tamper a b one two eq
    let tampered := replaceCell v (a.1+1) (w.cells (a.1+1))
    have free : Spare tampered (fun i => (tampered.cells i).2) := fun _ => rfl
    have watch := (shadow_future M (changed_shadow u y (a.1+1)) free
      (t := a.1+2) (fun stop => Probe.State.noConfusion (bad.symm.trans stop))).1
    have yes := watch.1.trans (congrArg Sum.inl bad)
    exact .inr ⟨u.1.trans ((congrArg Sum.inl (one.1.1.trans two.1.1.symm)).trans y.1.symm),
      u.2.1.trans ((one.1.2.trans two.1.2.symm).trans y.2.1.symm),a.1+1,a.1+2,
      congrArg (machine M).halted yes,congrArg (machine M).accept yes⟩

def Everywhere (A : Machine Q Γ) :=
  ∀ n, 8 ≤ n → ∀ x : Word n, ∀ R, Legal A R → R ≤ n+n → ¬Brief A x R (n+n)

theorem everywhere : Everywhere (machine M) := by
  intro n long x R legal lim small
  obtain ⟨k,room,many⟩ := Probe.too_many long
  have fits : Universal.TableauProof.Fits (machine M) (n+n) R n :=
    ⟨Nat.le_refl _,legal.1,lim,legal.2⟩
  exact Nat.not_lt_of_ge (packing (machine M) fits small (Probe.distinct_tags k)
    (Sample n) (seen M x room) (apart M)) many

theorem counterexample {F : Family} (fast : InP F) :
    ∃ (U V : Type) (A : Machine U V) (p : Nat → Nat), Poly p ∧
      A.Decides p F ∧ Everywhere A := by
  obtain ⟨U,V,A,p,hp,ok⟩ := fast
  exact ⟨_,_,machine A,time p,time_poly hp,decides A ok,everywhere A⟩

end PNP.Pure.Tape.TraceBound.Anti.Wrap

#print axioms PNP.Pure.Tape.TraceBound.Anti.Wrap.changed_shadow
#print axioms PNP.Pure.Tape.TraceBound.Anti.Wrap.seen
#print axioms PNP.Pure.Tape.TraceBound.Anti.Wrap.apart
#print axioms PNP.Pure.Tape.TraceBound.Anti.Wrap.everywhere
#print axioms PNP.Pure.Tape.TraceBound.Anti.Wrap.counterexample
