import PNP.PureArityAlternating

/-!
# Ordering the certificates for a tight lower bound

There are 2^q distinct q-bit certificates in reverse order of inclusion.
Here reverse order means only that if the i-th is below the j-th,
then j ≤ i. No two incomparable certificates need to be ordered by
inclusion. The proof uses the final bit to order two blocks.
-/

namespace PNP.Pure.Arity

open Tape

variable {m q : Nat}

theorem restore : ∀ {n i : Nat}, n ≤ i → n + (i - n) = i
  | 0, i, _ => Nat.zero_add i
  | n+1, 0, h => False.elim (Nat.not_succ_le_zero n h)
  | n+1, i+1, h =>
    (Nat.succ_add n _).trans <| congrArg Nat.succ <|
      (congrArg (n + ·) (Nat.succ_sub_succ i n)).trans (restore (Nat.le_of_succ_le_succ h))

theorem old_below {x y : Word q} {a b : Bool}
    (le : Sub (snoc x a) (snoc y b)) : Sub x y :=
  fun t hit =>
    have first : snoc x a ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ = x t := dite_eq_left t.isLt
    have last : snoc y b ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ = y t := dite_eq_left t.isLt
    last.symm.trans (le _ (first.trans hit))

theorem last_conflict (x y : Word q) : ¬Sub (snoc x true) (snoc y false) :=
  fun le =>
    have first : snoc x true ⟨q, Nat.lt_succ_self q⟩ = true :=
      dite_eq_right (Nat.lt_irrefl _)
    have last : snoc y false ⟨q, Nat.lt_succ_self q⟩ = false :=
      dite_eq_right (Nat.lt_irrefl _)
    Bool.noConfusion (last.symm.trans (le _ first))

def Ordered (m : Nat) (tag : Nat → Word q) :=
  ∀ i j, i < m → j < m → Sub (tag i) (tag j) → j ≤ i

def two_blocks (m : Nat) (tag : Nat → Word q) (i : Nat) : Word (q+1) :=
  if i < m then snoc (tag i) true else snoc (tag (i-m)) false

theorem ordered_blocks {tag : Nat → Word q} (prev : Ordered m tag) :
    Ordered (m+m) (two_blocks m tag) :=
  fun i j hi hj le =>
    have left : ∀ u, u < m → two_blocks m tag u = snoc (tag u) true :=
      fun _ h => ite_eq_left h
    have right : ∀ u, m ≤ u → two_blocks m tag u = snoc (tag (u-m)) false :=
      fun _ h => ite_eq_right (Nat.not_lt_of_ge h)
    have bound : ∀ u, m ≤ u → u < m+m → u-m < m :=
      fun _ ge lt => Nat.lt_of_add_lt_add_left (Nat.lt_of_le_of_lt (Nat.le_of_eq (restore ge)) lt)
    (Nat.lt_or_ge i m).elim
      (fun first => (Nat.lt_or_ge j m).elim
        (fun second => prev i j first second (old_below ((left i first) ▸ (left j second) ▸ le)))
        (fun second => False.elim (last_conflict _ _ ((left i first) ▸ (right j second) ▸ le))))
      (fun first => (Nat.lt_or_ge j m).elim
        (fun second => Nat.le_trans (Nat.le_of_lt second) first)
        (fun second =>
          have old := prev _ _ (bound _ first hi) (bound _ second hj)
            (old_below ((right i first) ▸ (right j second) ▸ le))
          Nat.le_trans (Nat.le_of_eq (restore second).symm) <|
            Nat.le_trans (Nat.add_le_add_left old m) (Nat.le_of_eq (restore first))))

theorem ordered_tags : ∀ q, ∃ tag : Nat → Word q, Ordered (2^q) tag
  | 0 => ⟨fun _ _ => false, fun _ _ _ hj _ =>
      Nat.le_trans (Nat.le_of_lt_succ hj) (Nat.zero_le _)⟩
  | q+1 => (ordered_tags q).elim fun tag h =>
    have eq : 2^(q+1) = 2^q + 2^q := (Nat.pow_succ _ _).trans (Nat.mul_two _)
    ⟨two_blocks (2^q) tag, eq.symm ▸ ordered_blocks h⟩

theorem reverse_labels (enough : m ≤ 2^q) :
    ∃ label : Fin m → Word q, ∀ i j, Sub (label i) (label j) → j.val ≤ i.val :=
  (ordered_tags q).elim fun tag h =>
    ⟨fun i => tag i.val, fun i j =>
      h i.val j.val (Nat.lt_of_lt_of_le i.isLt enough) (Nat.lt_of_lt_of_le j.isLt enough)⟩

end PNP.Pure.Arity

#print axioms PNP.Pure.Arity.restore
#print axioms PNP.Pure.Arity.old_below
#print axioms PNP.Pure.Arity.last_conflict
#print axioms PNP.Pure.Arity.ordered_blocks
#print axioms PNP.Pure.Arity.ordered_tags
#print axioms PNP.Pure.Arity.reverse_labels
