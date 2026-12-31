import PNP.PureHeadsStep

/-!
# Bounded finite-position control is polynomial-time on one tape

The simulation initializes all markers in one transition. Each further
transition uses at most 2*n+3 steps. A terminal label is already a
halting scan state, so absorbing halts account for all spare time.
-/

namespace PNP.Pure.Tape.Heads

variable {I Q : Type} {C : Control I Q} {n k t u : Nat} {b : Bool}
variable {x : Word n} {s : Scene I Q}

def Finished (C : Control I Q) (x : Word n) (t : Nat) (b : Bool) :=
  (machine C).halted ((machine C).after x t).state = true ∧ (machine C).result x t = b

theorem Finished.delay (h : Finished C x t b) (le : t ≤ u) :
    Finished C x u b :=
  have eq := (machine C).stable x h.1 le
  ⟨(congrArg (machine C).halted eq).trans h.1,
    (congrArg (machine C).accept eq).trans h.2⟩

theorem final_label {q : Q} (done : C.exit q = some b)
    (eq : ((machine C).after x t).state = .scan q) : Finished C x t b :=
  ⟨(congrArg (machine C).halted eq).trans (congrArg Option.isSome done),
    (congrArg (machine C).accept eq).trans (congrArg answer done)⟩

theorem time_step {d : Nat} (h : t ≤ u+d) (k : Nat) :
    t+d*k ≤ u+d*(k+1) :=
  Nat.le_trans (Nat.add_le_add_right h (d*k))
    (Nat.le_of_eq ((Nat.add_assoc u d (d*k)).trans
      (congrArg (Nat.add u) (Nat.add_comm d (d*k)))))

theorem Run.execute (path : Run C x s k b) :
    ∀ {a : Nat → Cell C} {u : Nat}, Layout C x s a →
      Matches ((machine C).after x u) (.scan s.label) 0 a →
      Finished C x (u+(2*n+3)*k) b :=
  Run.rec (motive := fun r j v _ =>
    ∀ {a : Nat → Cell C} {u : Nat}, Layout C x r a →
      Matches ((machine C).after x u) (.scan r.label) 0 a →
      Finished C x (u+(2*n+3)*j) v)
    (fun {_ _} done {_ _} _ ready => final_label done ready.1)
    (fun {_ j _} go _ ih {_ _} layout ready =>
      ((layout.step go).run ready).elim fun _ step =>
        (ih layout.after step.2).delay (time_step step.1 j))
    path

theorem simulation (path : Run C x (beginAt C) k b) :
    Finished C x (1+(2*n+3)*k) b :=
  (prepare C x).elim fun _ init =>
    (path.execute (first_layout C x) init.2).delay (Nat.add_le_add_right init.1 _)

def clock (t : Nat → Nat) (n : Nat) := 1 + (2*n+3)*t n

theorem clock_poly {t : Nat → Nat} (poly : Poly t) : Poly (clock t) :=
  (Poly.constant 1).add ((((Poly.constant 2).mul .variableN).add (.constant 3)).mul poly)

theorem decides (C : Control I Q) {t : Nat → Nat} {F : Family} (dec : Bounded C t F) :
    (machine C).Decides (clock t) F :=
  fun n w => (dec n w).elim fun _ hk => hk.elim fun _ ans =>
    have bound := Nat.add_le_add_left (Nat.mul_le_mul_left (2*n+3) ans.1) 1
    have out := (simulation ans.2.1).delay bound
    ⟨out.1,ans.2.2.trans (bit_congr out.2.symm)⟩

theorem in_p {I Q : Type} (C : Control I Q) {t : Nat → Nat} {F : Family}
    (poly : Poly t) (dec : Bounded C t F) : InP F :=
  ⟨_,_,machine C,_,clock_poly poly,decides C dec⟩

end PNP.Pure.Tape.Heads

#print axioms PNP.Pure.Tape.Heads.Finished.delay
#print axioms PNP.Pure.Tape.Heads.final_label
#print axioms PNP.Pure.Tape.Heads.time_step
#print axioms PNP.Pure.Tape.Heads.Run.execute
#print axioms PNP.Pure.Tape.Heads.simulation
#print axioms PNP.Pure.Tape.Heads.clock_poly
#print axioms PNP.Pure.Tape.Heads.decides
#print axioms PNP.Pure.Tape.Heads.in_p
