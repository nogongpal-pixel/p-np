import PNP.PureArity
import PNP.PureAlternating

/-!
# A lower bound for a fixed language that has a linear clock

The parity of the initial run of ones changes at every step on the
prefix chain. The projected lower bound applies even to nonuniform
verifiers with arbitrary finite witness widths. This example is in P,
so the bound is not sufficient for a separation.
-/

namespace PNP.Pure.Arity

open Tape Hostile Alternating

variable {n q i j k d : Nat}

theorem prefix_order (n : Nat) (h : i ≤ j) :
    Sub (prefixWord n i) (prefixWord n j) :=
  fun _ hit => (truth _).mpr (Nat.lt_of_lt_of_le ((truth _).mp hit) h)

theorem single_flip (i j : Fin n) (ne : i ≠ j) :
    prefixWord n i.val j = prefixWord n (i.val+1) j :=
  bool_agree
    ⟨fun hit => prefix_order n (Nat.le_succ i.val) j hit,
     fun hit =>
      have le : j.val ≤ i.val := Nat.le_of_lt_succ ((truth _).mp hit)
      (truth _).mpr <| (Nat.lt_or_eq_of_le le).elim id
        (fun eq => False.elim <| ne (Fin.ext eq.symm))⟩

theorem changes (b : Bool) : b ≠ (!b) :=
  match b with
  | true => fun h => nomatch h
  | false => fun h => nomatch h

theorem all_bits (n : Nat) : FullArity (Alternating.language n) :=
  fun i =>
    ⟨prefixWord n i.val, prefixWord n (i.val+1), single_flip i, fun same =>
      changes (toggle i.val) <|
        (Alternating.parity (Nat.le_of_lt i.isLt)).symm.trans <|
          (bool_agree same).trans (Alternating.parity i.isLt)⟩

def path (n i : Nat) := prefixWord n (i+i)

theorem drops_prefix (h : k+k ≤ n) : Drops (Alternating.language n) (path n) k :=
  fun i hi =>
    have last : i+1+(i+1) ≤ n := Nat.le_trans (Nat.add_le_add hi hi) h
    have end_at : i+i+1 ≤ i+1+(i+1) :=
      Nat.le_trans (Nat.le_succ _) (Nat.le_of_eq (twice_step _).symm)
    ⟨prefixWord n (i+i+1), prefix_order n (Nat.le_succ _), prefix_order n end_at,
      (Alternating.parity (Nat.le_trans end_at last)).trans (congrArg Bool.not (even i)),
      fun yes => Bool.noConfusion
        (yes.symm.trans ((Alternating.parity last).trans (even (i+1))))⟩

theorem alternating_arity (p : Program (Fin (n+q))) (check : Checks p (Alternating.language n))
    (len : k+k ≤ n) :
    ∃ r, r ≤ q ∧ n+r+p.negs ≤ p.size+1 ∧ k+2^r ≤ 2^(r+p.negs) :=
  eliminate_support check (all_bits n) (drops_prefix len)

theorem alternating_projection (p : Program (Fin (n+q)))
    (check : Checks p (Alternating.language n)) (room : 2^d+2^d ≤ n) :
    n+d ≤ p.size :=
  gate_bound check (all_bits n) (drops_prefix room) (Nat.le_refl _)

theorem nonuniform_bound :
    ∃ F, InP F ∧ InNP F ∧ ∀ n d, 2^d+2^d ≤ n →
      ∀ q, ∀ p : Program (Fin (n+q)), Checks p (F n) → n+d ≤ p.size :=
  ⟨Alternating.language, Alternating.linear, p_subset_np Alternating.linear,
    fun _ _ room _ p check => alternating_projection p check room⟩

end PNP.Pure.Arity

#print axioms PNP.Pure.Arity.prefix_order
#print axioms PNP.Pure.Arity.single_flip
#print axioms PNP.Pure.Arity.changes
#print axioms PNP.Pure.Arity.all_bits
#print axioms PNP.Pure.Arity.drops_prefix
#print axioms PNP.Pure.Arity.alternating_arity
#print axioms PNP.Pure.Arity.alternating_projection
#print axioms PNP.Pure.Arity.nonuniform_bound
