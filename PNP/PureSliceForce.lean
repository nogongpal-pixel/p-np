import PNP.PureSliceFrames

/-!
# Refining the decider budget without enlarging the window

Fix a budget d and a requested common prefix. One higher budget D
suffices at every window b. A miss at (D,b) forces a *single* pair
inside b which collides for every machine in every budget through d.
The proof gives no small bound on D.
-/

namespace PNP.Pure.Tape.Slice

open PNP.Pure.Tape.Window

variable {Q Γ : Type} {M : Machine Q Γ} {F : Family} {r : Frame} {q : Nat → Nat}
  {d k b i j a : Nat}

def ThroughAt (F : Family) (d k b : Nat) :=
  ∃ (n m : Nat) (x : Word n) (y : Word m), n ≤ b ∧ m ≤ b ∧ F n x ∧ ¬ F m y ∧
    Prefix k x y ∧ ∀ i, i ≤ d → Against (budget i) x y

theorem ThroughAt.mono (pair : ThroughAt F d k a) (budget_le : i ≤ d)
    (prefix_le : j ≤ k) (window_le : a ≤ b) : ThroughAt F i j b := by
  obtain ⟨n,m,x,y,hn,hm,yes,no,pre,all⟩ := pair
  exact ⟨n,m,x,y,Nat.le_trans hn window_le,Nat.le_trans hm window_le,yes,no,
    ⟨Nat.lt_of_le_of_lt prefix_le pre.1,Nat.lt_of_le_of_lt prefix_le pre.2.1,
      fun t le => pre.2.2 t (Nat.le_trans le prefix_le)⟩,
    fun t le => all t (Nat.le_trans le budget_le)⟩

theorem ThroughAt.long (pair : ThroughAt F d k b) : k < b := by
  obtain ⟨_,_,_,_,hn,_,_,_,pre,_⟩ := pair
  exact Nat.lt_of_lt_of_le pre.1 hn

theorem ThroughAt.misses (pair : ThroughAt F d k b) (h : Shows M r q F) :
    miss M r q d b = true := by
  obtain ⟨n,m,x,y,hn,hm,yes,no,_,all⟩ := pair
  apply (h.miss_iff d b).mpr
  rintro ⟨S,Δ,N,size,_,ok⟩
  exact PairAt.excludes
    ⟨n,m,x,y,hn,hm,yes,no,all d (Nat.le_refl _) N size⟩ ok

theorem through_at_iff : PairThrough F d k ↔ ∃ b, ThroughAt F d k b := by
  constructor
  · rintro ⟨n,m,x,y,pair⟩
    exact ⟨n+m,n,m,x,y,Nat.le_add_right _ _,Nat.le_add_left _ _,pair⟩
  · rintro ⟨_,n,m,x,y,_,_,pair⟩
    exact ⟨n,m,x,y,pair⟩

/-- The choice of D is made before the window. The same pair of
words suffices for all lower budgets and their entire machine classes. -/
theorem Shows.force (h : Shows M r q F) (d k : Nat) :
    ∃ D, d ≤ D ∧ ∀ b, miss M r q D b = true → ThroughAt F d k b := by
  let ss := (window d).map budget
  obtain ⟨u,stops,project⟩ := h.refined (bundle ss) k
  obtain ⟨v,cover⟩ := Window.covered (trialFrame u)
  refine ⟨d+v,Nat.le_add_right _ _,?_⟩
  intro b hit
  have smaller := miss_down (Nat.le_add_left v d) hit
  have lost := missAt_mono cover (Nat.le_refl _) smaller
  have bad := (h.missAt_iff_failures (trialFrame u) b).mp lost u.machine (trial_size u)
  rcases bad with ⟨n,x,_,late⟩ | ⟨_,n,m,x,y,hn,hm,yes,no,eq⟩
  · exact (late (stops n x)).elim
  · have pair := project n m x y yes no eq
    have all := bundle_covers ss pair.2
    exact ⟨n,m,x,y,hn,hm,yes,no,pair.1,
      fun i le => all (budget i) (mapped_mem budget (window_mem le))⟩

end PNP.Pure.Tape.Slice

#print axioms PNP.Pure.Tape.Slice.ThroughAt.mono
#print axioms PNP.Pure.Tape.Slice.ThroughAt.long
#print axioms PNP.Pure.Tape.Slice.ThroughAt.misses
#print axioms PNP.Pure.Tape.Slice.through_at_iff
#print axioms PNP.Pure.Tape.Slice.Shows.force
