import PNP.PureLiftRound

/-!
# Polynomial clock and semantics of the transformed verifier

Every input length is handled, including unfinished pairs. The semantic
formula is parametrized by a decomposition n = 6*k+d with d < 6.
-/

namespace PNP.Pure.Tape.Lift

variable {Q Γ : Type} (M : Machine Q Γ) {T : Nat → Nat} {V : Family}
variable {a : Nat → Cell Γ} {u : Stream} {k n d : Nat}

def tagsFrom (u : Stream) (endBit : Bool) : Nat → Nat → Bool
  | _, 0 => endBit
  | i, h+1 =>
    if valid (tag u (3*i)) then tagsFrom u endBit (i+1) h else high (tag u (3*i))

def finish (T : Nat → Nat) (z : Stream) (k d : Nat) : Bool :=
  if d = 0 then M.result (takeWord z k) (T k) else false

def lastCost (T : Nat → Nat) (n : Nat) := oneCost n + 3*T n

def allowance (T : Nat → Nat) (n h : Nat) := lastCost T n + oneCost n * h

def clock (T : Nat → Nat) (n : Nat) := 1 + allowance T n n

theorem clock_poly (poly : Poly T) : Poly (clock T) :=
  have p := Poly.variableN
  have one := Poly.constant 1
  have three := Poly.constant 3
  have scan := (three.add (p.add one)).add three
  have cost := scan.add (p.add three)
  have last := cost.add (three.mul poly)
  one.add (last.add (cost.mul p))

theorem count_le (h : n = 6*k+d) : k ≤ n :=
  Nat.le_trans (Nat.le_add_left k (5*k)) <|
    Nat.le_trans (Nat.le_of_eq (Nat.succ_mul 5 k).symm) <|
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq h.symm)

theorem launch_le (poly : Poly T) (eq : n = 6*k+0) :
    1+(3*k+1)+3*T k ≤ lastCost T n :=
  have le : 3*k ≤ n :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 3))))
      (Nat.le_of_eq eq.symm)
  have head : 1+(3*k+1) ≤ oneCost n :=
    Nat.le_trans (Nat.add_le_add (Nat.le_succ_of_le (Nat.le_succ 1)) (Nat.succ_le_succ le))
      (Nat.le_trans (Nat.le_add_right _ 3) (Nat.le_add_right _ _))
  Nat.add_le_add head (Nat.mul_le_mul_left _ (lengths_increase poly (count_le eq)))

theorem done (poly : Poly T) (decides : M.Decides T V)
    (w : Work M (emitted n u) k a) (zone : Zone u a (3*k) (edge k 0 d) clearFace)
    (eq : n = 6*k+d) (lt : d < 6) :
    Stops (machine M) .read (3*k) a (finish M T (emitted n u) k d) (lastCost T n) := by
  cases d with
  | zero =>
    have halt := (decides k (takeWord (emitted n u) k)).1
    exact (launch M w zone halt).pad (launch_le poly eq)
  | succ d =>
    exact (short M zone eq (Nat.zero_lt_succ _) lt).pad (Nat.le_add_right _ _)

theorem allowance_step (T : Nat → Nat) (n h : Nat) :
    oneCost n + allowance T n h = allowance T n (h+1) :=
  (Nat.add_comm _ _).trans (Nat.add_assoc _ _ _)

theorem process (poly : Poly T) (decides : M.Decides T V)
    (len : n = 6*k+d) (lt : d < 6)
    {i h : Nat} (sum : i+h=k) (w : Work M (emitted n u) i a)
    (zone : Zone u a (3*i) (edge i h d) clearFace) :
    Stops (machine M) .read (3*i) a
      (tagsFrom u (finish M T (emitted n u) k d) i h) (allowance T n h) := by
  induction h generalizing i a with
  | zero =>
    change i = k at sum
    subst i
    exact done M poly decides w zone len lt
  | succ h ih =>
    have total := len.trans (congrArg (fun j => 6*j+d) sum.symm)
    have amount := allowance_step T n h
    rcases round M w zone total with keep | stop
    · obtain ⟨good, b, travel, work, rest⟩ := keep
      have later := ih ((Nat.succ_add i h).trans sum) work rest
      have eq : tagsFrom u (finish M T (emitted n u) k d) i (h+1) =
          tagsFrom u (finish M T (emitted n u) k d) (i+1) h := ite_eq_left good
      exact eq.symm ▸ (later.precede travel).pad (Nat.le_of_eq amount)
    · have eq : tagsFrom u (finish M T (emitted n u) k d) i (h+1) =
          high (tag u (3*i)) := ite_eq_right (Bool.eq_false_iff.mp stop.1)
      exact eq.symm ▸ stop.2.pad (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq amount))

def meaning (T : Nat → Nat) (x : Word n) (k d : Nat) :=
  tagsFrom (stream x) (finish M T (emitted n (stream x)) k d) 0 k

theorem semantics (poly : Poly T) (decides : M.Decides T V) (x : Word n)
    (len : n = 6*k+d) (lt : d < 6) :
    (machine M).halted ((machine M).after x (clock T n)).state = true ∧
    (machine M).result x (clock T n) = meaning M T x k d := by
  have size : edge 0 k d = n :=
    (add_eq (Nat.zero_add _) rfl).trans len.symm
  have zone : Zone (stream x) (initialized M x) 0 (edge 0 k d) clearFace :=
    (congrArg (Zone (stream x) (initialized M x) 0 · clearFace) size).symm.mp (input_zone M x)
  have run := process M poly decides len lt (Nat.zero_add k) (input_work M x _) zone
  exact run.read (initial_match M x)
    (Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_left _ (count_le len)) _) _)

def verifier (T : Nat → Nat) : Family :=
  fun n x => (machine M).result x (clock T n) = true

theorem verifier_time (poly : Poly T) (decides : M.Decides T V) : InP (verifier M T) :=
  ⟨_, _, machine M, _, clock_poly poly, fun n x =>
    (chunks 5 n).elim fun _ h => h.elim fun _ eq =>
      ⟨(semantics M poly decides x eq.2 eq.1).1, Iff.rfl⟩⟩

end PNP.Pure.Tape.Lift

#print axioms PNP.Pure.Tape.Lift.clock_poly
#print axioms PNP.Pure.Tape.Lift.process
#print axioms PNP.Pure.Tape.Lift.semantics
#print axioms PNP.Pure.Tape.Lift.verifier_time
