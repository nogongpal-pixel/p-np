import PNP.PureWindowFixed
import PNP.PureLiftProgram

/-!
# Simulation after a bounded initial segment of a computation

A source machine is embedded into a larger finite control and a tape
track with injectively mapped positions. The local transition condition
covers the state, head, changed symbol and any permanent track invariant.
No equality of tape functions is needed.
-/

namespace PNP.Pure.Tape.Branch

variable {Q Γ R Δ : Type} {M : Machine Q Γ} {N : Machine R Δ}

structure View (M : Machine Q Γ) (N : Machine R Δ) where
  pos : Nat → Nat
  inject : ∀ i j, pos i = pos j → i = j
  state : Q → R
  read : Δ → Γ
  valid : Nat → Δ → Prop
  halt : ∀ q, N.halted (state q) = M.halted q
  accept : ∀ q, N.accept (state q) = M.accept q
  rule : ∀ q i a, valid i a →
    let src := M.rule q (read a)
    let dst := N.rule (state q) a
    dst.next = state src.next ∧ advance (pos i) dst.move = pos (advance i src.move) ∧
      valid i dst.write ∧ read dst.write = src.write

def Tracks (V : View M N) (a : Nat → Δ) (b : Nat → Γ) :=
  ∀ i, V.valid i (a (V.pos i)) ∧ V.read (a (V.pos i)) = b i

def Follows (V : View M N) (d : Config R Δ) (z : Config Q Γ) :=
  d.state = V.state z.state ∧ d.head = V.pos z.head ∧ Tracks V d.cells z.cells

def Launch (V : View M N) {n m : Nat} (x : Word n) (y : Word m) (s : Nat) :=
  ∃ a, Goes N N.start 0 (N.load x).cells (V.state M.start) (V.pos 0) a s ∧
    Tracks V a (M.load y).cells

def Says (N : Machine R Δ) {n : Nat} (x : Word n) (t : Nat) (P : Prop) :=
  N.halted (N.after x t).state = true ∧ (P ↔ N.result x t = true)

variable {V : View M N} {a : Nat → Δ} {b : Nat → Γ}
variable {d : Config R Δ} {z : Config Q Γ} {n m s t : Nat} {x : Word n} {y : Word m}

theorem Tracks.put (h : Tracks V a b) (i : Nat) (w : Δ) (v : Γ)
    (keep : V.valid i w) (read : V.read w = v) :
    Tracks V (Tape.put a (V.pos i) w) (Tape.put b i v) := by
  intro j
  by_cases hit : j = i
  · subst j
    rw [put_here,put_here]
    exact ⟨keep,read⟩
  · have away : V.pos j ≠ V.pos i := fun eq => hit (V.inject j i eq)
    rw [put_away _ _ away,put_away _ _ hit]
    exact h j

theorem Follows.step (h : Follows V d z) : Follows V (N.step d) (M.step z) := by
  let src := M.rule z.state (z.cells z.head)
  let dst := N.rule d.state (d.cells d.head)
  have seen := h.2.2 z.head
  have transition : dst.next = V.state src.next ∧
      advance d.head dst.move = V.pos (advance z.head src.move) ∧
      V.valid z.head dst.write ∧ V.read dst.write = src.write := by
    unfold src dst
    rw [h.1,h.2.1,← seen.2]
    exact V.rule _ _ _ seen.1
  refine ⟨transition.1,transition.2.1,?_⟩
  change Tracks V (Tape.put d.cells d.head dst.write) (Tape.put z.cells z.head src.write)
  have stable := h.2.2.put z.head dst.write src.write transition.2.2.1 transition.2.2.2
  exact (congrArg (fun j => Tracks V (Tape.put d.cells j dst.write)
    (Tape.put z.cells z.head src.write)) h.2.1).mpr stable

theorem advance_simulation (start : Follows V (N.after x s) (M.load y)) :
    ∀ t, Follows V (N.after x (s+t)) (M.after y t)
  | 0 => start
  | t+1 => (advance_simulation start t).step

theorem Launch.ready (h : Launch V x y s) :
    ∃ u, u ≤ s ∧ Follows V (N.after x u) (M.load y) := by
  obtain ⟨a,run,track⟩ := h
  have initial : Matches (N.after x 0) N.start 0 (N.load x).cells :=
    ⟨rfl,rfl,fun _ => rfl⟩
  obtain ⟨u,le,done⟩ := run.run initial
  refine ⟨u,Nat.le_trans le (Nat.le_of_eq (Nat.zero_add _)),done.1,done.2.1,?_⟩
  intro j
  rw [done.2.2]
  exact track j

theorem Launch.decides {T : Nat → Nat} {F : Family} (h : Launch V x y s)
    (check : M.Decides T F) (bound : s + T m ≤ t) : Says N x t (F m y) := by
  obtain ⟨u,le,start⟩ := h.ready
  have state := (advance_simulation start (T m)).1
  have stopped : N.halted (N.after x (u+T m)).state = true :=
    (congrArg N.halted state).trans ((V.halt _).trans (check m y).1)
  have late := N.stable x stopped (Nat.le_trans (Nat.add_le_add_right le _) bound)
  exact ⟨(congrArg N.halted late).trans stopped,(check m y).2.trans
    (bit_congr ((congrArg N.accept (late.trans state)).trans (V.accept _)).symm)⟩

theorem transfer {F G : Family} (check : InP F)
    (agree : ∀ n (x : Word n), G n x ↔ F n x) : InP G := by
  obtain ⟨Q,Γ,A,T,h,ok⟩ := check
  exact ⟨Q,Γ,A,T,h,fun n x => ⟨(ok n x).1,(agree n x).trans (ok n x).2⟩⟩

end PNP.Pure.Tape.Branch

#print axioms PNP.Pure.Tape.Branch.Tracks.put
#print axioms PNP.Pure.Tape.Branch.Follows.step
#print axioms PNP.Pure.Tape.Branch.advance_simulation
#print axioms PNP.Pure.Tape.Branch.Launch.ready
#print axioms PNP.Pure.Tape.Branch.Launch.decides
#print axioms PNP.Pure.Tape.Branch.transfer
