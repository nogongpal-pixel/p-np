import PNP.PureTriplesStep

/-!
# Initial correspondence for ordinary input, padding and blanks

Each ordinary bit represents its fixed Lift triple. Every fill cell
represents the hole triple. After one step the unique origin marker
is in place, including when the padded input is empty.
-/

namespace PNP.Pure.Tape.Pad.Triples

variable {Q Γ : Type} {n m i : Nat} (M : Machine Q Γ)

def initial (x : Word n) (m : Nat) := start (packed M) (extra M) x m

theorem read_encoded (t : Lift.Tag) : ∀ r, read (encoded M t) r = M.code (Lift.digit t (offset r))
  | none | some false | some true => rfl

theorem read_vacant : ∀ r, read (vacant M) r = M.blank
  | none | some false | some true => rfl

theorem read_flag (z : Block Γ) : ∀ r, read (flag z) r = read z r
  | none | some false | some true => rfl

theorem inside (x : Word n) (low : i < n+m) :
    (initial M x m).cells i = encoded M (Lift.symbol x i) := by
  by_cases before : i < n
  · have tag : Lift.symbol x i = Lift.fixed (x ⟨i,before⟩) := dite_eq_left before
    exact (dite_eq_left before).trans (congrArg (encoded M) tag.symm)
  · have tag : Lift.symbol x i = Lift.hole := dite_eq_right before
    exact (dite_eq_right before).trans
      ((ite_eq_left low).trans (congrArg (encoded M) tag.symm))

theorem outside (x : Word n) (high : n+m ≤ i) :
    (initial M x m).cells i = vacant M :=
  have past := Nat.not_lt_of_ge (Nat.le_trans (Nat.le_add_right _ _) high)
  (dite_eq_right past).trans (ite_eq_right (Nat.not_lt_of_ge high))

theorem unmarked (x : Word n) (m i : Nat) : ((initial M x m).cells i).1 = false :=
  (Nat.lt_or_ge i (n+m)).elim
    (fun lt => congrArg Prod.fst (inside M x lt))
    (fun ge => congrArg Prod.fst (outside M x ge))

theorem load_agrees (x : Word n) (m : Nat) :
    Agrees (initial M x m).cells (M.load (Lift.encode x m)).cells := by
  intro i r
  rcases Nat.lt_or_ge i (n+m) with low | high
  · have hit : place i r < Lift.width n m := Nat.lt_of_lt_of_le
      (Nat.add_lt_add_left (offset_lt r) (3*i)) (Nat.mul_le_mul_left 3 low)
    have cell : (M.load (Lift.encode x m)).cells (place i r) =
        M.code (Lift.line x (place i r)) := dite_eq_left hit
    exact (congrArg (fun z => read z r) (inside M x low)).trans
      ((read_encoded M _ r).trans
        ((congrArg M.code (Lift.at_digit x i _ (offset_lt r))).symm.trans cell.symm))
  · have past : Lift.width n m ≤ place i r :=
      Nat.le_trans (Nat.mul_le_mul_left 3 high) (Nat.le_add_right _ _)
    have cell : (M.load (Lift.encode x m)).cells (place i r) = M.blank :=
      dite_eq_right (Nat.not_lt_of_ge past)
    exact (congrArg (fun z => read z r) (outside M x high)).trans
      ((read_vacant M r).trans cell.symm)

variable {a : Nat → Block Γ} {b : Nat → Γ}

theorem mark_origin (blank : ∀ i, (a i).1 = false) : Origin (put a 0 (flag (a 0))) := by
  intro j
  by_cases hit : j = 0
  · subst j
    exact congrArg Prod.fst (put_here _ _ _)
  · exact (congrArg Prod.fst (put_away _ _ hit)).trans ((blank j).trans (decide_eq_false hit).symm)

theorem Agrees.mark (h : Agrees a b) : Agrees (put a 0 (flag (a 0))) b := by
  intro i r
  by_cases hit : i = 0
  · subst i
    exact (congrArg (fun z => read z r) (put_here _ _ _)).trans
      ((read_flag _ r).trans (h 0 r))
  · exact (congrArg (fun z => read z r) (put_away _ _ hit)).trans (h i r)

theorem setup (x : Word n) (m : Nat) :
    Sim ((packed M).step (initial M x m)) (M.load (Lift.encode x m)) :=
  ⟨none,rfl,rfl,mark_origin (unmarked M x m),(load_agrees M x m).mark⟩

theorem correspondence (x : Word n) (m : Nat) :
    ∀ t, Sim (march (packed M) (initial M x m) (t+1)) (M.after (Lift.encode x m) t)
  | 0 => setup M x m
  | t+1 => (correspondence x m t).step M

theorem observed (x : Word n) (m t : Nat) :
    let z := march (packed M) (initial M x m) (t+1)
    (packed M).halted z.state = M.halted (M.after (Lift.encode x m) t).state ∧
    (packed M).accept z.state = M.result (Lift.encode x m) t :=
  have run := correspondence M x m t
  ⟨run.outputs M.halted,run.outputs M.accept⟩

def clock (T p : Nat → Nat) (n : Nat) := T (Lift.width n (p n)) + 1

variable {T p : Nat → Nat} {G : Family}

theorem clock_poly (time : Poly T) (len : Poly p) : Poly (clock T p) :=
  (time.compose ((Poly.constant 3).mul (Poly.variableN.add len))).add (.constant 1)

theorem works (check : M.Decides T G) (p : Nat → Nat) :
    Works (packed M) (extra M) p (clock T p)
      (fun n x => G (Lift.width n (p n)) (Lift.encode x (p n))) :=
  fun n x =>
    have original := check _ (Lift.encode x (p n))
    have simulated := observed M x (p n) (T (Lift.width n (p n)))
    ⟨simulated.1.trans original.1,original.2.trans (bit_congr simulated.2.symm)⟩

end PNP.Pure.Tape.Pad.Triples

#print axioms PNP.Pure.Tape.Pad.Triples.read_encoded
#print axioms PNP.Pure.Tape.Pad.Triples.read_vacant
#print axioms PNP.Pure.Tape.Pad.Triples.read_flag
#print axioms PNP.Pure.Tape.Pad.Triples.inside
#print axioms PNP.Pure.Tape.Pad.Triples.outside
#print axioms PNP.Pure.Tape.Pad.Triples.unmarked
#print axioms PNP.Pure.Tape.Pad.Triples.load_agrees
#print axioms PNP.Pure.Tape.Pad.Triples.mark_origin
#print axioms PNP.Pure.Tape.Pad.Triples.Agrees.mark
#print axioms PNP.Pure.Tape.Pad.Triples.setup
#print axioms PNP.Pure.Tape.Pad.Triples.correspondence
#print axioms PNP.Pure.Tape.Pad.Triples.observed
#print axioms PNP.Pure.Tape.Pad.Triples.clock_poly
#print axioms PNP.Pure.Tape.Pad.Triples.works
