import PNP.PureArityAlternating

/-!
# The support factor in the inversion bound is necessary

The extra bit y chooses the interval of acceptance on a rising chain.
In zero-based coordinates the checker is

    (x₂ OR (x₀ AND y)) AND NOT (x₃ OR (x₁ AND y)).

There is one inversion and one witness pin. At prefix lengths one and
three it accepts using different witnesses. At all even prefix lengths
it rejects every witness.
-/

namespace PNP.Pure.Arity

open Tape Hostile Alternating

def fork : Program (Fin (4+1)) :=
  .gate .both ⟨0,by decide⟩ ⟨4,by decide⟩ <|
  .gate .either (some ⟨2,by decide⟩) none <|
  .gate .both (some (some ⟨1,by decide⟩)) (some (some ⟨4,by decide⟩)) <|
  .gate .either (some (some (some ⟨3,by decide⟩))) none <|
  .inv none <|
  .gate .both (some (some (some none))) none (.output none)

def forkLabel (x : Word 4) :=
  ∃ y : Word 1, output fork (append x y) = true

theorem fork_spec : Checks (q := 1) fork forkLabel := fun _ => Iff.rfl

theorem fork_cost : fork.size = 6 ∧ fork.negs = 1 := ⟨rfl, rfl⟩

theorem fork_odd :
    forkLabel (prefixWord 4 1) ∧ forkLabel (prefixWord 4 3) :=
  ⟨⟨fun _ => true, rfl⟩, ⟨fun _ => false, rfl⟩⟩

theorem fork_even :
    ¬forkLabel (prefixWord 4 0) ∧ ¬forkLabel (prefixWord 4 2) ∧
    ¬forkLabel (prefixWord 4 4) :=
  have mismatch : ∀ b : Bool, (b && !b) = true → False := fun
    | true, h => nomatch h
    | false, h => nomatch h
  ⟨fun yes => yes.elim fun _ hit => (nomatch hit),
    fun yes => yes.elim fun y hit => mismatch (y ⟨0, Nat.zero_lt_succ _⟩) hit,
    fun yes => yes.elim fun _ hit => (nomatch hit)⟩

theorem fork_changes : ∀ i : Fin 4,
    ¬(forkLabel (prefixWord 4 i.val) ↔ forkLabel (prefixWord 4 (i.val+1)))
  | ⟨0,_⟩ => fun same => fork_even.1 (same.mpr fork_odd.1)
  | ⟨1,_⟩ => fun same => fork_even.2.1 (same.mp fork_odd.1)
  | ⟨2,_⟩ => fun same => fork_even.2.1 (same.mpr fork_odd.2)
  | ⟨3,_⟩ => fun same => fork_even.2.2 (same.mp fork_odd.2)
  | ⟨k+4,h⟩ => False.elim (Nat.not_lt_of_ge (Nat.le_add_left 4 k) h)

theorem fork_essential : FullArity forkLabel :=
  fun i => ⟨prefixWord 4 i.val, prefixWord 4 (i.val+1), single_flip i, fork_changes i⟩

theorem fork_drops : Drops forkLabel (path 4) 2
  | 0, _ => ⟨prefixWord 4 1, prefix_order 4 (Nat.le_succ _),
      prefix_order 4 (Nat.le_succ _), fork_odd.1, fork_even.2.1⟩
  | 1, _ => ⟨prefixWord 4 3, prefix_order 4 (Nat.le_succ _),
      prefix_order 4 (Nat.le_succ _), fork_odd.2, fork_even.2.2⟩
  | k+2, h => False.elim (Nat.not_lt_of_ge (Nat.le_add_left 2 k) h)

theorem fork_support {Y : List (Fin 1)} (keep : WitnessSupport 4 1 fork Y) :
    1 ≤ Y.length :=
  have two := single_bound fork_spec fork_cost.2 keep fork_drops
  Nat.le_of_not_lt fun below =>
    have cap : 2^Y.length ≤ 2^0 :=
      Nat.pow_le_pow_right (Nat.zero_lt_succ _) (Nat.le_of_lt_succ below)
    Nat.not_succ_le_self 1 (Nat.le_trans two cap)

theorem tight_rank :
    ∃ Y : List (Fin 1), Y.Nodup ∧ WitnessSupport 4 1 fork Y ∧
      Y.length = 1 ∧ 2 + 2^Y.length = 2^(Y.length+fork.negs) :=
  ⟨positions 1, positions_unique 1, all_certificates _ _ _, rfl, rfl⟩

theorem witness_needed :
    ¬(∀ (n q k : Nat) (f : Word n → Prop) (p : Program (Fin (n+q))) (x : Nat → Word n),
        Checks p f → FullArity f → Drops f x k → k < 2^p.negs) :=
  fun rule => Nat.lt_irrefl 2 (rule 4 1 2 _ fork _ fork_spec fork_essential fork_drops)

theorem deterministic_needs_two (p : Program (Fin 4)) (solves : Solves p forkLabel) :
    2 ≤ p.negs :=
  have strict := ordinary_bound solves fork_drops
  Nat.le_of_not_lt fun below => Nat.not_le_of_lt strict <|
    Nat.pow_le_pow_right (i := p.negs) (j := 1) (Nat.zero_lt_succ _)
      (Nat.le_of_lt_succ below)

theorem sharp_drop_example :
    ∃ (f : Word 4 → Prop) (p : Program (Fin (4+1))),
      FullArity f ∧ Drops f (path 4) 2 ∧ Checks (q := 1) p f ∧ p.negs = 1 ∧
      (∀ r : Program (Fin 4), Solves r f → 2 ≤ r.negs) :=
  ⟨forkLabel, fork, fork_essential, fork_drops, fork_spec, fork_cost.2,
    deterministic_needs_two⟩

end PNP.Pure.Arity

#print axioms PNP.Pure.Arity.fork_spec
#print axioms PNP.Pure.Arity.fork_cost
#print axioms PNP.Pure.Arity.fork_odd
#print axioms PNP.Pure.Arity.fork_even
#print axioms PNP.Pure.Arity.fork_changes
#print axioms PNP.Pure.Arity.fork_essential
#print axioms PNP.Pure.Arity.fork_drops
#print axioms PNP.Pure.Arity.fork_support
#print axioms PNP.Pure.Arity.tight_rank
#print axioms PNP.Pure.Arity.witness_needed
#print axioms PNP.Pure.Arity.deterministic_needs_two
#print axioms PNP.Pure.Arity.sharp_drop_example
