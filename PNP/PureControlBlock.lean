import PNP.PureCursor

/-!
# Finite control fragments with two exits

A fragment consists of finitely many internal labels and two Boolean
destinations. A test does not write the store. A motion, even a stay,
uses the source language's explicit update. This keeps the path rules
literal without identifying extensionally equal functions.
-/

namespace PNP.Pure.Tape.Cursor.ControlCode

abbrev Target (S : Type) := Sum S Bool
abbrev Action (S : Type) := Target S × Option Move

structure Block where
  State : Type
  states : List State
  covers : ∀ q, q ∈ states
  eq : DecidableEq State
  start : State
  key : State → Nat
  act : State → Bool → Option Bool → Action State

variable {S T : Type} {A B : Block} {n : Nat} {x : Word n}
  {s u v : Store} {b a : Bool} {t k : Nat}

def route (f : S → T) (exit : Bool → Target T) : Target S → Target T
  | .inl q => .inl (f q)
  | .inr b => exit b

def rewire (f : S → T) (exit : Bool → Target T) (act : Action S) : Action T :=
  (route f exit act.1,act.2)

structure Link (A B : Block) (f : A.State → B.State)
    (exit : Bool → Target B.State) : Prop where
  key : ∀ q, B.key (f q) = A.key q
  act : ∀ q z w, B.act (f q) z w = rewire f exit (A.act q z w)

def observe (A : Block) (x : Word n) (q : A.State) (s : Store) : Action A.State :=
  A.act q (s (A.key q) == 0) (Heads.look x (s (A.key q)))

def update (n : Nat) (s : Store) (i : Nat) : Option Move → Store
  | none => s
  | some d => write s i (Heads.shift n (s i) d)

inductive Path (A : Block) (x : Word n) :
    Target A.State → Store → Nat → Store → Bool → Prop where
  | done (s : Store) (b : Bool) : Path A x (.inr b) s 0 s b
  | step {q : A.State} {s t u b} :
      Path A x (observe A x q s).1 (update n s (A.key q) (observe A x q s).2) t u b →
      Path A x (.inl q) s (t+1) u b

def Yields (A : Block) (x : Word n) (s u : Store) (b : Bool) (t : Nat) :=
  ∃ j, j ≤ t ∧ Path A x (.inl A.start) s j u b

variable {f : A.State → B.State} {exit : Bool → Target B.State}

theorem Link.observe_eq (emb : Link A B f exit) (x : Word n) (q : A.State) (s : Store) :
    observe B x (f q) s = rewire f exit (observe A x q s) := by
  unfold observe
  rw [emb.key q]
  exact emb.act q _ _

/-- Follow the chosen continuation as soon as the inner fragment exits. -/
theorem splice (emb : Link A B f exit) {q : Target A.State} (h : Path A x q s t u b)
    (tail : Path B x (exit b) u k v a) :
    Path B x (route f exit q) s (t+k) v a := by
  induction h with
  | done =>
    rw [Nat.zero_add]
    exact tail
  | @step q s t u b _ ih =>
    rw [Nat.succ_add]
    apply Path.step (q := f q)
    rw [emb.observe_eq,emb.key]
    exact ih tail

theorem lift_path (emb : Link A B f Sum.inr) {q : Target A.State}
    (h : Path A x q s t u b) : Path B x (route f Sum.inr q) s t u b :=
  splice emb h (.done _ _)


end PNP.Pure.Tape.Cursor.ControlCode

#print axioms PNP.Pure.Tape.Cursor.ControlCode.Link.observe_eq
#print axioms PNP.Pure.Tape.Cursor.ControlCode.splice
#print axioms PNP.Pure.Tape.Cursor.ControlCode.lift_path
