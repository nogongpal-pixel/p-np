import PNP.PureCrossPiece

/-!
# Recombining two runs with the same crossing sequence

The active run supplies the state, head and currently visited half of Z.
The dormant run supplies the other half. At a crossing we advance the
dormant run to the matching arrival and exchange the roles of the runs.
The combined duration is bounded by the sum of the original durations.
-/

namespace PNP.Pure.Tape.Cross

variable {Q Γ : Type}

structure Paired (M : Machine Q Γ) (c : Nat) (b : Bool)
    (k u : Nat) (A B Z : Config Q Γ) : Prop where
  here : side c A.head = b
  there : side c B.head = b
  focus : Pointer Z A
  first : Half c b Z A
  second : Half c (!b) Z B
  records : route M c k A = route M c u B

def Joined (M : Machine Q Γ) (c k u : Nat) (A B Z : Config Q Γ) :=
  ∃ w, w ≤ k+u ∧ route M c w Z = route M c k A ∧
    ((finish M w Z).state = (finish M k A).state ∨
      (finish M w Z).state = (finish M u B).state)

variable {M : Machine Q Γ} {c k u : Nat} {b : Bool} {A B Z : Config Q Γ}

theorem add_tick {w : Nat} (h : w ≤ k+u) : w+1 ≤ k+1+u :=
  Nat.le_trans (Nat.succ_le_succ h) (Nat.le_of_eq (Nat.succ_add k u).symm)

theorem Paired.local_move (h : Paired M c b (k+1) u A B Z)
    (stay : side c A.head = side c (M.step A).head) :
    Paired M c b k u (M.step A) B (M.step Z) ∧
    (Joined M c k u (M.step A) B (M.step Z) → Joined M c (k+1) u A B Z) :=
  have step := active M h.here h.focus h.first
  have here := (congrArg (side c) h.focus.2).trans h.here
  have localZ := (congrArg (side c) h.focus.2).trans
    (stay.trans (congrArg (side c) step.1.2).symm)
  ⟨⟨stay.symm.trans h.here, h.there, step.1, step.2, (idle M here).trans h.second,
     (local_step M k stay).symm.trans h.records⟩,
   fun rest => rest.elim fun w hw =>
     ⟨w+1, add_tick hw.1, (local_step M w localZ).trans
       (hw.2.1.trans (local_step M k stay).symm), hw.2.2⟩⟩

theorem Paired.change_side (h : Paired M c b (k+1) u A B Z)
    (crossed : side c A.head ≠ side c (M.step A).head) :
    ∃ v, v < u ∧ ∃ D, Paired M c (!b) v k D (M.step A) (M.step Z) ∧
      (Joined M c v k D (M.step A) (M.step Z) → Joined M c (k+1) u A B Z) :=
  have step := active M h.here h.focus h.first
  have here := (congrArg (side c) h.focus.2).trans h.here
  have next : side c (M.step A).head = !b :=
    Bool.eq_not_of_ne (fun bad => crossed (h.here.trans bad.symm))
  have crossedZ : side c Z.head ≠ side c (M.step Z).head :=
    fun bad => crossed ((congrArg (side c) h.focus.2).symm.trans
      (bad.trans (congrArg (side c) step.1.2)))
  have arrival := (movement M A crossed).1.trans (congrArg (gate c) h.here)
  have both := h.records.symm.trans (crossing_step M k crossed)
  (chase M c b _ _ u B h.there both).elim fun v hv =>
    hv.2.elim fun D hd =>
      have land := hd.1.trans arrival.symm
      have pending : Half c (!!b) (M.step Z) (M.step A) :=
        fun i w => step.2 i (w.trans (Bool.not_not b))
      have activeD : Half c (!b) (M.step Z) D :=
        ((idle M here).trans h.second).trans hd.2.2.1.symm
      ⟨v, hv.1, D,
       ⟨(congrArg (side c) land).trans next, next,
        ⟨step.1.1.trans hd.2.1.symm, step.1.2.trans land.symm⟩,
        activeD, pending, hd.2.2.2.1⟩,
       fun rest => rest.elim fun w hw =>
         have bound := Nat.le_trans hw.1 (Nat.le_trans (Nat.le_of_eq (Nat.add_comm v k))
           (Nat.add_le_add_left (Nat.le_of_lt hv.1) k))
         have eq := congr (congrArg List.cons step.1.1) (hw.2.1.trans hd.2.2.2.1)
         ⟨w+1, add_tick bound, (crossing_step M w crossedZ).trans
           (eq.trans (crossing_step M k crossed).symm),
           hw.2.2.elim
             (fun right => Or.inr (right.trans (congrArg Config.state hd.2.2.2.2)))
             (fun left => Or.inl left)⟩⟩

/-- Each recursion consumes a step of the active run. The dormant run
consumes at least one step when the two sides exchange roles. -/
theorem join_bounded (M : Machine Q Γ) (c : Nat) :
    ∀ (d k u : Nat) (b : Bool) (A B Z : Config Q Γ),
      k+u ≤ d → Paired M c b k u A B Z → Joined M c k u A B Z
  | _, 0, _, _, _, _, _, _, h => ⟨0, Nat.zero_le _, rfl, Or.inl h.focus.1⟩
  | 0, k+1, u, _, _, _, _, bound, _ =>
    False.elim (Nat.not_succ_le_zero _ (Nat.le_trans
      (Nat.le_of_eq (Nat.succ_add k u).symm) bound))
  | d+1, k+1, u, b, A, B, Z, bound, h =>
    have less : k+u ≤ d := Nat.le_of_succ_le_succ (Nat.le_trans
      (Nat.le_of_eq (Nat.succ_add k u).symm) bound)
    if same : side c A.head = side c (M.step A).head then
      have visit := h.local_move same
      visit.2 (join_bounded M c d k u b (M.step A) B (M.step Z) less visit.1)
    else
      (h.change_side same).elim fun v hv =>
        hv.2.elim fun D switched =>
          have shorter := Nat.le_trans (Nat.le_of_eq (Nat.add_comm v k))
            (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hv.1) k) less)
          switched.2 (join_bounded M c d v k (!b) D (M.step A) (M.step Z)
            shorter switched.1)

theorem Paired.join (h : Paired M c b k u A B Z) : Joined M c k u A B Z :=
  join_bounded M c (k+u) k u b A B Z (Nat.le_refl _) h

end PNP.Pure.Tape.Cross

#print axioms PNP.Pure.Tape.Cross.Paired.here
#print axioms PNP.Pure.Tape.Cross.Paired.there
#print axioms PNP.Pure.Tape.Cross.Paired.focus
#print axioms PNP.Pure.Tape.Cross.Paired.first
#print axioms PNP.Pure.Tape.Cross.Paired.second
#print axioms PNP.Pure.Tape.Cross.Paired.records
#print axioms PNP.Pure.Tape.Cross.add_tick
#print axioms PNP.Pure.Tape.Cross.Paired.local_move
#print axioms PNP.Pure.Tape.Cross.Paired.change_side
#print axioms PNP.Pure.Tape.Cross.join_bounded
#print axioms PNP.Pure.Tape.Cross.Paired.join
