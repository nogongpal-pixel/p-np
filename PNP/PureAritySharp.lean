import PNP.PureArityStrict
import PNP.PureArityFork

/-!
# Exact gate counts for a four-bit projected language

All verifiers for forkLabel need at least five gates. A deterministic
five-gate circuit uses two inversions. Restricting the verifier to one
inversion raises the minimum to six, even with any finite number of
certificate bits. The six-gate fork attains both support inequalities.
-/

namespace PNP.Pure.Arity

open Tape Hostile

def direct : Program (Fin 4) :=
  .inv ⟨1,by decide⟩ <|
  .gate .both (some ⟨0,by decide⟩) none <|
  .gate .either (some (some ⟨2,by decide⟩)) none <|
  .inv (some (some (some ⟨3,by decide⟩))) <|
  .gate .both (some none) none (.output none)

theorem accepts_direct (a b c d e : Bool)
    (ok : ((c || (a && e)) && !(d || (b && e))) = true) :
    ((c || (a && !b)) && !d) = true :=
  have terms := (and_bit _ _).mpr ok
  have bad : (d || (b && e)) = true → False :=
    fun hit => Bool.noConfusion (hit.symm.trans ((dual_true _).mp terms.2))
  have no_d : (!d) = true := match d with
    | false => rfl
    | true => False.elim (bad ((or_bit _ _).mp (.inl rfl)))
  have move : e = true → (!b) = true :=
    fun h => match b with
    | false => rfl
    | true => False.elim (bad ((or_bit _ _).mp (.inr ((and_bit _ _).mp ⟨rfl,h⟩))))
  (and_bit _ _).mp ⟨increasing_binary .either id
    (increasing_binary .both id move) terms.1, no_d⟩

theorem accepts_fork (a b c d : Bool)
    (ok : ((c || (a && !b)) && !d) = true) :
    ((c || (a && !b)) && !(d || (b && !b))) = true :=
  have vanish : (b && !b) = false := match b with
    | true => rfl
    | false => rfl
  have eq : (d || (b && !b)) = d :=
    (congrArg (fun t => d || t) vanish).trans (Bool.or_false _)
  (congrArg (fun t => (c || (a && !b)) && !t) eq).trans ok

theorem direct_solves : Solves direct forkLabel :=
  fun x =>
    let a := x ⟨0,by decide⟩
    let b := x ⟨1,by decide⟩
    let c := x ⟨2,by decide⟩
    let d := x ⟨3,by decide⟩
    ⟨fun yes => yes.elim fun y ok => accepts_direct a b c d (y ⟨0,by decide⟩) ok,
     fun ok => ⟨fun _ => !b, accepts_fork a b c d ok⟩⟩

theorem direct_cost : direct.size = 5 ∧ direct.negs = 2 := ⟨rfl,rfl⟩

theorem fork_minimum {q : Nat} (p : Program (Fin (4+q))) (spec : Checks p forkLabel) :
    5 ≤ p.size :=
  gate_bound (d := 1) spec fork_essential fork_drops (Nat.le_refl 2)

theorem fork_single {q : Nat} (p : Program (Fin (4+q))) (spec : Checks p forkLabel)
    (one : p.negs = 1) : 6 ≤ p.size :=
  single_sharp_sizing (d := 0) spec fork_essential fork_drops one (Nat.lt_succ_self 1)

theorem jointly_tight :
    ∃ Y : List (Fin 1), Y.Nodup ∧ WitnessSupport 4 1 fork Y ∧ Y.length = 1 ∧
      4 + Y.length + fork.negs = fork.size ∧ 2 + 2^Y.length = 2^(Y.length+fork.negs) :=
  tight_rank.elim fun Y hy =>
    ⟨Y, hy.1, hy.2.1, hy.2.2.1, congrArg (fun r => 4 + r + fork.negs) hy.2.2.1, hy.2.2.2⟩

theorem exact_tradeoff :
    ∃ f : Word 4 → Prop, FullArity f ∧
      (∃ p : Program (Fin 4), Solves p f ∧ p.size = 5 ∧ p.negs = 2) ∧
      (∃ p : Program (Fin (4+1)), Checks (q := 1) p f ∧ p.size = 6 ∧ p.negs = 1) ∧
      (∀ p : Program (Fin 4), Solves p f → 2 ≤ p.negs) ∧
      ∀ q, ∀ p : Program (Fin (4+q)), Checks p f →
        5 ≤ p.size ∧ 1 ≤ p.negs ∧ (p.negs ≤ 1 → 6 ≤ p.size) :=
  ⟨forkLabel, fork_essential, ⟨direct, direct_solves, direct_cost⟩,
    ⟨fork, fork_spec, fork_cost⟩, deterministic_needs_two, fun _ p spec =>
      have required : 1 ≤ p.negs :=
        Nat.le_of_not_lt fun lt =>
          have zero := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt)
          have lost := zero_drops spec zero fork_drops
          Nat.noConfusion lost
      ⟨fork_minimum p spec, required, fun at_most =>
        fork_single p spec (Nat.le_antisymm at_most required)⟩⟩

theorem excess_needed :
    ¬(∀ (n q k d : Nat) (f : Word n → Prop) (p : Program (Fin (n+q))) (x : Nat → Word n),
        Checks p f → FullArity f → Drops f x k → 2^d ≤ k → n+d+1 ≤ p.size) :=
  fun rule => Nat.not_succ_le_self 5
    (rule 4 0 2 1 _ direct _ (no_witness direct_solves) fork_essential fork_drops
      (Nat.le_refl 2))

end PNP.Pure.Arity

#print axioms PNP.Pure.Arity.accepts_direct
#print axioms PNP.Pure.Arity.accepts_fork
#print axioms PNP.Pure.Arity.direct_solves
#print axioms PNP.Pure.Arity.direct_cost
#print axioms PNP.Pure.Arity.fork_minimum
#print axioms PNP.Pure.Arity.fork_single
#print axioms PNP.Pure.Arity.jointly_tight
#print axioms PNP.Pure.Arity.exact_tradeoff
#print axioms PNP.Pure.Arity.excess_needed
