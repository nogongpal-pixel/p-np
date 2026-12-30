import PNP.PureIndex
import PNP.PureUniform

/-!
# Reordering machine codes without changing a single clock

The two special controls halt immediately with opposite constant
answers. Their time fields range over all codes. We may exchange
these two rows at any chosen clock without changing validity, the
time field, or the set of rows. No efficiency of the exchange rule
is assumed.
-/

namespace PNP.Pure.Tape.Order

open PNP.Pure.Tape.Index Uniform

theorem next_pack (p : Nat × Nat) :
    pack (following p).1 (following p).2 = pack p.1 p.2 + 1 := by
  rcases p with ⟨x,y⟩
  cases x with
  | zero =>
    change diagonal (y+1) = diagonal (0+y) + y + 1
    rw [Nat.zero_add]
    rfl
  | succ x =>
    change diagonal (x+(y+1)) + (y+1) = diagonal (x+1+y) + y + 1
    rw [Nat.succ_add]
    rfl

theorem pack_unpack : ∀ i, pack (Tape.Index.unpack i).1 (Tape.Index.unpack i).2 = i
  | 0 => rfl
  | i+1 => (next_pack (Tape.Index.unpack i)).trans (congrArg Nat.succ (pack_unpack i))

def literal (b : Bool) : Machine (Threshold.State 0) (Option Bool) :=
  { Threshold.machine 0 with accept := fun _ => b }

def mark (b : Bool) := machineCode (literal b)

theorem legal (b : Bool) (k : Nat) : Good (pack (mark b) k) := by
  have ctrl := control_pack (literal b) k
  refine ⟨⟨_,_,literal b,ctrl⟩,fun n x => (stop_ok _ ctrl x).trans ?_⟩
  exact (truth _).mpr (Nat.zero_le _)

theorem answer (b : Bool) (k n : Nat) (x : Word n) :
    listing (pack (mark b) k) n x = b :=
  listing_ok (literal b) (control_pack _ _) x

theorem marks_differ : mark false ≠ mark true := by
  intro eq
  have same := congrArg (fun i => listing (pack i 0) 0 (zeros 0)) eq
  exact Bool.false_ne_true ((answer false 0 0 _).symm.trans (same.trans (answer true 0 0 _)))

/-- Parameterizing the table codes keeps the kernel's reductions symbolic. -/
structure Rows where
  code : Bool → Nat
  distinct : code false ≠ code true
  good : ∀ b k, Good (pack (code b) k)
  bit : ∀ b k n (x : Word n), listing (pack (code b) k) n x = b

def rows : Rows := ⟨mark, marks_differ, legal, answer⟩

variable (s : Rows)

def exchange (c : Nat) :=
  if c = s.code false then s.code true else if c = s.code true then s.code false else c

theorem exchange_zero : exchange s (s.code false) = s.code true := ite_eq_left rfl

theorem exchange_one : exchange s (s.code true) = s.code false :=
  (ite_eq_right (Ne.symm s.distinct)).trans (ite_eq_left rfl)

theorem exchange_other {c : Nat} (f : c ≠ s.code false) (t : c ≠ s.code true) :
    exchange s c = c := (ite_eq_right f).trans (ite_eq_right t)

theorem exchange_twice (c : Nat) : exchange s (exchange s c) = c := by
  by_cases h : c = s.code false
  · subst c
    exact (congrArg (exchange s) (exchange_zero s)).trans (exchange_one s)
  by_cases k : c = s.code true
  · subst c
    exact (congrArg (exchange s) (exchange_one s)).trans (exchange_zero s)
  exact (congrArg (exchange s) (exchange_other s h k)).trans (exchange_other s h k)

theorem exchange_valid (c k : Nat) : Good (pack c k) → Good (pack (exchange s c) k) := by
  intro h
  by_cases f : c = s.code false
  · subst c
    rw [exchange_zero s]
    exact s.good true k
  by_cases t : c = s.code true
  · subst c
    rw [exchange_one s]
    exact s.good false k
  rw [exchange_other s f t]
  exact h

def reorder (swap : Nat → Bool) (i : Nat) : Nat :=
  withPair i fun c k => pack (if swap k then exchange s c else c) k

theorem reorder_at (swap : Nat → Bool) (c k : Nat) :
    reorder s swap (pack c k) = pack (if swap k then exchange s c else c) k :=
  with_pack c k (fun a b => pack (if swap b then exchange s a else a) b)

theorem clock_kept (swap : Nat → Bool) (i : Nat) : limit (reorder s swap i) = limit i :=
  limit_pack _ _

theorem twice (swap : Nat → Bool) (i : Nat) : reorder s swap (reorder s swap i) = i := by
  have atPair : ∀ c k, reorder s swap (reorder s swap (pack c k)) = pack c k := by
    intro c k
    rw [reorder_at s, reorder_at s]
    cases swap k with
    | false => rfl
    | true => exact congrArg (fun x => pack x k) (exchange_twice s c)
  exact (pack_unpack i) ▸ atPair (Tape.Index.unpack i).1 (Tape.Index.unpack i).2

theorem legal_next (swap : Nat → Bool) (i : Nat) : Good i → Good (reorder s swap i) := by
  have atPair : ∀ c k, Good (pack c k) → Good (reorder s swap (pack c k)) := by
    intro c k h
    rw [reorder_at s]
    cases swap k with
    | false => exact h
    | true => exact exchange_valid s c k h
  exact (pack_unpack i) ▸ atPair (Tape.Index.unpack i).1 (Tape.Index.unpack i).2

def Preserves (permutation : Nat → Nat) :=
  (∀ i, permutation (permutation i) = i) ∧
  (∀ i, limit (permutation i) = limit i) ∧
  (∀ i, Good (permutation i) ↔ Good i)

theorem preserves (swap : Nat → Bool) : Preserves (reorder s swap) :=
  ⟨twice s swap, clock_kept s swap,
   fun i => ⟨fun h => (twice s swap i) ▸ legal_next s swap _ h, legal_next s swap i⟩⟩

theorem choice (b : Bool) :
    (if b then exchange s (s.code false) else s.code false) = s.code b := by
  cases b with
  | false => rfl
  | true => exact (exchange_zero s)

theorem reading (swap : Nat → Bool) (k n : Nat) (x : Word n) :
    listing (reorder s swap (pack (s.code false) k)) n x = swap k :=
  have eq : reorder s swap (pack (s.code false) k) = pack (s.code (swap k)) k :=
    (reorder_at s swap (s.code false) k).trans (congrArg (fun c => pack c k) (choice s (swap k)))
  (congrArg (fun i => listing i n x) eq).trans (s.bit (swap k) k n x)

end PNP.Pure.Tape.Order

#print axioms PNP.Pure.Tape.Order.next_pack
#print axioms PNP.Pure.Tape.Order.pack_unpack
#print axioms PNP.Pure.Tape.Order.legal
#print axioms PNP.Pure.Tape.Order.answer
#print axioms PNP.Pure.Tape.Order.marks_differ
#print axioms PNP.Pure.Tape.Order.exchange_zero
#print axioms PNP.Pure.Tape.Order.exchange_one
#print axioms PNP.Pure.Tape.Order.exchange_other
#print axioms PNP.Pure.Tape.Order.exchange_twice
#print axioms PNP.Pure.Tape.Order.exchange_valid
#print axioms PNP.Pure.Tape.Order.reorder_at
#print axioms PNP.Pure.Tape.Order.clock_kept
#print axioms PNP.Pure.Tape.Order.twice
#print axioms PNP.Pure.Tape.Order.legal_next
#print axioms PNP.Pure.Tape.Order.preserves
#print axioms PNP.Pure.Tape.Order.choice
#print axioms PNP.Pure.Tape.Order.reading
