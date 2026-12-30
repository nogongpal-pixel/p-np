import PNP.PureOrder

/-!
# The diagonal of a clock-preserving ordering

The answer is constant across every length. Each section costs zero
gates. Every involution of the codes gives a language outside P.
We exhibit a clock-preserving involution whose diagonal and complement
disagree with every NP language at arbitrarily large lengths.
-/

namespace PNP.Pure.Tape.Order

open PNP.Pure.Tape.Index Uniform

variable {π : Nat → Nat} {F : Family}

def flipAt (π : Nat → Nat) (n : Nat) := !(listing (π n) n (zeros n))

def diag (π : Nat → Nat) : Family := fun n _ => flipAt π n = true

theorem opposite (b : Bool) : (!b) ≠ b := by
  cases b <;> intro h <;> exact nomatch h

theorem free (π : Nat → Nat) (n : Nat) :
    ∃ p : Program (Fin n), p.size = 0 ∧ Solves p (diag π n) :=
  ⟨.const (flipAt π n) (.output none),rfl,fun _ => Iff.rfl⟩

theorem zero_size (π : Nat → Nat) : Small (diag π) :=
  ⟨_, Poly.constant 0,fun n => (free π n).elim fun p h => ⟨p,Nat.le_of_eq h.1,h.2⟩⟩

theorem monotone (π : Nat → Nat) (n : Nat) : Increasing (diag π n) :=
  fun _ _ _ h => h

theorem covered_iff (h : Preserves π) (F : Family) :
    InP F ↔ ∃ i, Good i ∧ ∀ n (x : Word n), F n x ↔ listing (π i) n x = true := by
  constructor
  · intro p
    obtain ⟨i,ok,spec⟩ := covers_good p
    refine ⟨π i,(h.2.2 i).mpr ok,?_⟩
    rw [h.1]
    exact spec
  · intro yes
    obtain ⟨i,ok,spec⟩ := yes
    exact in_p_of_good ((h.2.2 i).mpr ok) spec

theorem not_p (h : Preserves π) : ¬InP (diag π) := by
  intro easy
  obtain ⟨i,_,spec⟩ := (covered_iff h _).mp easy
  exact opposite _ (bool_agree (spec i (zeros i)))

theorem terminal_conflicts (h : Preserves π) : Collisions (diag π) :=
  (collisions_iff (fun n => ⟨fun _ => flipAt π n,fun _ => Iff.rfl⟩)).mpr (not_p h)

theorem sufficient (h : Preserves π) (np : InNP (diag π)) : ¬PeqNP :=
  fun eq => not_p h ((eq _).mpr np)

abbrev Table := Nat → Nat → Bool

def Stresses (π : Nat → Nat) (a : Table) :=
  ∀ i t, (∃ n, t ≤ n ∧ flipAt π n ≠ a i n) ∧ (∃ n, t ≤ n ∧ flipAt π n = a i n)

def pattern (s : Rows) (a : Table) (k : Nat) :=
  withPair k fun r _ => withPair r fun i flag =>
    if readBit flag then !(a i (pack (s.code false) k)) else a i (pack (s.code false) k)

def slot (s : Rows) (i : Nat) (b : Bool) (t : Nat) :=
  pack (s.code false) (pack (pack i (bit b)) t)

theorem late (s : Rows) (i : Nat) (b : Bool) (t : Nat) : t ≤ slot s i b t :=
  Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)

theorem control_point (s : Rows) (a : Table) (i : Nat) (b : Bool) (t : Nat) :
    let n := slot s i b t
    flipAt (reorder s (pattern s a)) n = !(if b then !(a i n) else a i n) := by
  let k := pack (pack i (bit b)) t
  have eq : pattern s a k = (if b then !(a i (pack (s.code false) k))
      else a i (pack (s.code false) k)) := by
    unfold pattern
    unfold k
    rw [with_pack, with_pack, read_bit]
  exact congrArg Bool.not ((reading s (pattern s a) k _ (zeros _)).trans eq)

theorem both_signs (s : Rows) (a : Table) : Stresses (reorder s (pattern s a)) a := by
  intro i t
  refine ⟨⟨slot s i false t,late s i false t,?_⟩,⟨slot s i true t,late s i true t,?_⟩⟩
  · intro same
    exact opposite _ ((control_point s a i false t).symm.trans same)
  · exact (control_point s a i true t).trans (involution _).symm

theorem arbitrary_table (a : Table) : ∃ π, Preserves π ∧ Stresses π a :=
  ⟨_,preserves rows (pattern rows a),both_signs rows a⟩

def answers : Table := fun i n => npListing i n (zeros n)

def NotEventually (F : Family) :=
  ∀ G, InNP G → ∀ t, ∃ n, t ≤ n ∧ ¬(F n (zeros n) ↔ G n (zeros n))

def complement (F : Family) : Family := fun n x => ¬F n x

theorem mismatches (test : Stresses π answers) :
    NotEventually (diag π) ∧ NotEventually (complement (diag π)) := by
  constructor
  · intro G np t
    obtain ⟨i,spec⟩ := covers_np np
    obtain ⟨n,ge,no⟩ := (test i t).1
    exact ⟨n,ge,fun same => no (bool_agree (same.trans (spec n _)))⟩
  · intro G np t
    obtain ⟨i,spec⟩ := covers_np np
    obtain ⟨n,ge,same⟩ := (test i t).2
    refine ⟨n,ge,?_⟩
    intro agree
    have bad : (¬diag π n (zeros n)) ↔ diag π n (zeros n) :=
      (agree.trans (spec n _)).trans (bit_congr same.symm)
    have no : ¬diag π n (zeros n) := fun yes => bad.mpr yes yes
    exact no (bad.mp no)

theorem outside_np (no : NotEventually F) : ¬InNP F :=
  fun np => (no F np 0).elim fun _ h => h.2 Iff.rfl

theorem bad_order :
    ∃ π, Preserves π ∧ Small (diag π) ∧ Collisions (diag π) ∧
      NotEventually (diag π) ∧ NotEventually (complement (diag π)) :=
  (arbitrary_table answers).elim fun π h =>
    ⟨π,h.1,zero_size π,terminal_conflicts h.1,mismatches h.2⟩

theorem obstruction :
    ∃ π, Preserves π ∧ ¬InNP (diag π) ∧ ¬InNP (complement (diag π)) :=
  bad_order.elim fun π h =>
    ⟨π,h.1,outside_np h.2.2.2.1,outside_np h.2.2.2.2⟩

theorem invalid_rule :
    ¬(∀ π, Preserves π → InNP (diag π) ∨ InNP (complement (diag π))) :=
  fun rule => obstruction.elim fun π h => (rule π h.1).elim h.2.1 h.2.2

end PNP.Pure.Tape.Order

#print axioms PNP.Pure.Tape.Order.opposite
#print axioms PNP.Pure.Tape.Order.free
#print axioms PNP.Pure.Tape.Order.zero_size
#print axioms PNP.Pure.Tape.Order.monotone
#print axioms PNP.Pure.Tape.Order.covered_iff
#print axioms PNP.Pure.Tape.Order.not_p
#print axioms PNP.Pure.Tape.Order.terminal_conflicts
#print axioms PNP.Pure.Tape.Order.sufficient
#print axioms PNP.Pure.Tape.Order.late
#print axioms PNP.Pure.Tape.Order.control_point
#print axioms PNP.Pure.Tape.Order.both_signs
#print axioms PNP.Pure.Tape.Order.arbitrary_table
#print axioms PNP.Pure.Tape.Order.mismatches
#print axioms PNP.Pure.Tape.Order.outside_np
#print axioms PNP.Pure.Tape.Order.bad_order
#print axioms PNP.Pure.Tape.Order.obstruction
#print axioms PNP.Pure.Tape.Order.invalid_rule
