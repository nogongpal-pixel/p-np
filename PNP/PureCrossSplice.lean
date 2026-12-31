import PNP.PureCrossJoin

/-!
# Splicing two words at a fixed cut

The hybrid uses the left input strictly before c and the right input
from c onward. Its spliced run may have a different duration from either
original run. Absorbing halts let us compare the result at any deadline
by which the hybrid has also halted.
-/

namespace PNP.Pure.Tape.Cross

variable {Q Γ : Type} {M : Machine Q Γ} {n c t u v : Nat} {b : Bool}
variable {x y z : Word n}

theorem load_half (M : Machine Q Γ) (h : ∀ i : Fin n, side c i.val = b → z i = x i) :
    Half c b (M.load z) (M.load x) :=
  fun i w =>
    if inside : i < n then
      (dite_eq_left inside).trans
        ((congrArg M.code (h ⟨i,inside⟩ w)).trans
          (show (M.load x).cells i = M.code (x ⟨i,inside⟩) from dite_eq_left inside).symm)
    else (dite_eq_right inside).trans
      (show (M.load x).cells i = M.blank from dite_eq_right inside).symm

theorem loaded (hc : 0 < c)
    (left : ∀ i : Fin n, i.val < c → z i = x i)
    (right : ∀ i : Fin n, c ≤ i.val → z i = y i)
    (same : trace M x c t = trace M y c u) :
    Paired M c true t u (M.load x) (M.load y) (M.load z) :=
  ⟨side_left hc, side_left hc, ⟨rfl,rfl⟩,
    load_half M fun i sideEq => left i (Nat.lt_of_not_ge fun ge =>
      Bool.false_ne_true ((side_right ge).symm.trans sideEq)),
    load_half M fun i sideEq => right i (Nat.le_of_not_lt fun lt =>
      Bool.false_ne_true (sideEq.symm.trans (side_left lt))),
    same⟩

theorem same_end (eq : (finish M t (M.load x)).state = (finish M u (M.load y)).state) :
    (M.after x t).state = (M.after y u).state :=
  (congrArg Config.state (finish_load M x t)).symm.trans
    (eq.trans (congrArg Config.state (finish_load M y u)))

/-- The joined run reaches one of the two original final states.
This statement needs no halting assumption. -/
theorem splice_run (hc : 0 < c)
    (left : ∀ i : Fin n, i.val < c → z i = x i)
    (right : ∀ i : Fin n, c ≤ i.val → z i = y i)
    (same : trace M x c t = trace M y c u) :
    ∃ w, w ≤ t+u ∧ trace M z c w = trace M x c t ∧
      ((M.after z w).state = (M.after x t).state ∨
        (M.after z w).state = (M.after y u).state) :=
  (loaded hc left right same).join.elim fun w hw =>
    ⟨w, hw.1, hw.2.1, hw.2.2.elim
      (fun e => Or.inl (same_end e)) (fun e => Or.inr (same_end e))⟩

theorem splice_halt (hc : 0 < c)
    (left : ∀ i : Fin n, i.val < c → z i = x i)
    (right : ∀ i : Fin n, c ≤ i.val → z i = y i)
    (sx : M.halted (M.after x t).state = true)
    (sy : M.halted (M.after y u).state = true)
    (same : trace M x c t = trace M y c u) (answer : M.result x t = M.result y u) :
    ∃ w, w ≤ t+u ∧ trace M z c w = trace M x c t ∧
      M.halted (M.after z w).state = true ∧ M.result z w = M.result x t :=
  (splice_run hc left right same).elim fun w hw =>
    ⟨w, hw.1, hw.2.1, hw.2.2.elim
      (fun e => ⟨(congrArg M.halted e).trans sx, congrArg M.accept e⟩)
      (fun e => ⟨(congrArg M.halted e).trans sy, (congrArg M.accept e).trans answer.symm⟩)⟩

theorem stopped_state (first : M.halted (M.after x t).state = true)
    (second : M.halted (M.after x u).state = true) :
    (M.after x t).state = (M.after x u).state :=
  (M.stable x first (Nat.le_add_right t u)).symm.trans
    (M.stable x second (Nat.le_add_left u t))

/-- An extra transition from a halted state cannot extend the sequence. -/
theorem stopped_route (M : Machine Q Γ) (c : Nat) :
    ∀ (t : Nat) (A : Config Q Γ), M.halted (finish M t A).state = true →
      route M c (t+1) A = route M c t A
  | 0, A, stop =>
    have rule := M.absorbing A.state stop (A.cells A.head)
    have still : (M.step A).head = A.head :=
      congrArg (advance A.head) (congrArg Instruction.move rule)
    local_step M 0 (congrArg (side c) still.symm)
  | t+1, A, stop =>
    have later := stopped_route M c t (M.step A) stop
    congrArg (fun tail : List Q =>
      if side c A.head = side c (M.step A).head then tail else (M.step A).state :: tail)
      later

theorem trace_stable (c : Nat) (stop : M.halted (M.after x t).state = true)
    (later : t ≤ u) : trace M x c u = trace M x c t :=
  Nat.le.rec (motive := fun k _ => trace M x c k = trace M x c t) rfl
    (fun {k} le ih =>
      have eq := (congrArg Config.state (finish_load M x k)).trans (M.stable x stop le)
      (stopped_route M c k (M.load x) ((congrArg M.halted eq).trans stop)).trans ih) later

theorem stopped_trace (c : Nat) (first : M.halted (M.after x t).state = true)
    (second : M.halted (M.after x u).state = true) :
    trace M x c t = trace M x c u :=
  (trace_stable c first (Nat.le_add_right t u)).symm.trans
    (trace_stable c second (Nat.le_add_left u t))

/-- If all three inputs have halted, the hybrid retains the same trace
even when the two original runs give different Boolean answers. -/
theorem splice_trace (hc : 0 < c)
    (left : ∀ i : Fin n, i.val < c → z i = x i)
    (right : ∀ i : Fin n, c ≤ i.val → z i = y i)
    (sx : M.halted (M.after x t).state = true)
    (sy : M.halted (M.after y u).state = true)
    (sz : M.halted (M.after z v).state = true)
    (same : trace M x c t = trace M y c u) :
    trace M z c v = trace M x c t :=
  (splice_run hc left right same).elim fun w hw =>
    have done : M.halted (M.after z w).state = true :=
      hw.2.2.elim (fun e => (congrArg M.halted e).trans sx)
        (fun e => (congrArg M.halted e).trans sy)
    (stopped_trace c sz done).trans hw.2.1

theorem splice (hc : 0 < c)
    (left : ∀ i : Fin n, i.val < c → z i = x i)
    (right : ∀ i : Fin n, c ≤ i.val → z i = y i)
    (sx : M.halted (M.after x t).state = true)
    (sy : M.halted (M.after y u).state = true)
    (sz : M.halted (M.after z v).state = true)
    (same : trace M x c t = trace M y c u) (answer : M.result x t = M.result y u) :
    M.result z v = M.result x t :=
  (splice_halt hc left right sx sy same answer).elim fun _ hw =>
    (congrArg M.accept (stopped_state sz hw.2.2.1)).trans hw.2.2.2

theorem splice_mix (hc : 0 < c)
    (sx : M.halted (M.after x t).state = true)
    (sy : M.halted (M.after y u).state = true)
    (sz : M.halted (M.after (mix c x y) v).state = true)
    (same : trace M x c t = trace M y c u) (answer : M.result x t = M.result y u) :
    M.result (mix c x y) v = M.result x t :=
  splice hc (fun _ h => ite_eq_left h) (fun _ h => ite_eq_right (Nat.not_lt_of_ge h))
    sx sy sz same answer

end PNP.Pure.Tape.Cross

#print axioms PNP.Pure.Tape.Cross.load_half
#print axioms PNP.Pure.Tape.Cross.loaded
#print axioms PNP.Pure.Tape.Cross.same_end
#print axioms PNP.Pure.Tape.Cross.splice_run
#print axioms PNP.Pure.Tape.Cross.splice_halt
#print axioms PNP.Pure.Tape.Cross.stopped_state
#print axioms PNP.Pure.Tape.Cross.stopped_route
#print axioms PNP.Pure.Tape.Cross.trace_stable
#print axioms PNP.Pure.Tape.Cross.stopped_trace
#print axioms PNP.Pure.Tape.Cross.splice_trace
#print axioms PNP.Pure.Tape.Cross.splice
#print axioms PNP.Pure.Tape.Cross.splice_mix
