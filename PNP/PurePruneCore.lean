import PNP.PurePruneParity

/-!
# One verifier for every certificate length at least n

When m = k+(n+k), the total length is 2(n+k). The central split
moves k bits into the input. For the next value of m the verifier
first discards the final bit. These cases exhaust the admissible
lengths, including zero.
-/

namespace PNP.Pure.Tape.Pruning

open Window

variable {F V : Family} {n m : Nat}

theorem lengths (le : n ≤ m) : ∃ k, m = k+(n+k) ∨ m = k+(n+k)+1 := by
  induction le with
  | refl => exact ⟨0, Or.inl (Nat.zero_add n).symm⟩
  | step _ ih =>
    obtain ⟨k, eq⟩ := ih
    cases eq with
    | inl e => exact ⟨k, Or.inr (congrArg Nat.succ e)⟩
    | inr e =>
      exact ⟨k+1, Or.inl ((congrArg Nat.succ e).trans (Nat.succ_add k (n+(k+1))).symm)⟩

theorem double_even (l : Nat) : even (l+l) :=
  ⟨l, Nat.le_add_right _ _, rfl⟩

theorem double_odd (l : Nat) : ¬even (l+l+1) := by
  rintro ⟨j, _, eq⟩
  cases Nat.lt_or_ge l j with
  | inl h =>
    have low : l+l+1+1 ≤ j+j :=
      Nat.le_trans (Nat.le_of_eq (Nat.succ_add l (l+1)).symm) (Nat.add_le_add h h)
    exact Nat.not_succ_le_self _ (Nat.le_trans low (Nat.le_of_eq eq))
  | inr h =>
    exact Nat.not_succ_le_self _ (Nat.le_trans (Nat.le_of_eq eq.symm) (Nat.add_le_add h h))

theorem replies_even (V : Family) (x : Word n) (h : even (n+m)) :
    Replies (select V) x m ↔ Replies V x m :=
  lift_exists fun y => dispatch_even V (Branch.trimmed V) (append x y) h

theorem replies_odd (h : InP V) (x : Word n) (odd : ¬even (n+m+1)) :
    Replies (select V) x (m+1) ↔ Replies V x m :=
  (lift_exists fun y => dispatch_odd V (Branch.trimmed V) (append x y) odd).trans (Constant.add_last h x m).symm

theorem all_widths (h : InP V)
    (at_n : ∀ l (u : Word l), F l u ↔ Replies V u l) (p : Pruned F)
    (x : Word n) (le : n ≤ m) : F n x ↔ Replies (select V) x m := by
  obtain ⟨k, lengths_eq⟩ := lengths le
  have base := (p n x k).trans (bridge h at_n x k).symm
  have total := Nat.add_assoc n k (n+k)
  cases lengths_eq with
  | inl eq =>
    subst m
    have parity : even (n+(k+(n+k))) := total ▸ double_even (n+k)
    exact base.trans (replies_even V x parity).symm
  | inr eq =>
    subst m
    have parity : ¬even (n+(k+(n+k))+1) := total ▸ double_odd (n+k)
    exact base.trans (replies_odd h x parity).symm

theorem sufficient (assumptions : AtWidth F (fun n => n) ∧ Pruned F) : AllLengths F := by
  obtain ⟨⟨V, h, spec⟩, p⟩ := assumptions
  exact ⟨select V, select_p h, fun _ x _ le => all_widths h spec p x le⟩

theorem all_lengths_iff :
    AllLengths F ↔ AtWidth F (fun n => n) ∧ Pruned F :=
  ⟨AllLengths.necessary, sufficient⟩

end PNP.Pure.Tape.Pruning

#print axioms PNP.Pure.Tape.Pruning.lengths
#print axioms PNP.Pure.Tape.Pruning.double_even
#print axioms PNP.Pure.Tape.Pruning.double_odd
#print axioms PNP.Pure.Tape.Pruning.replies_even
#print axioms PNP.Pure.Tape.Pruning.replies_odd
#print axioms PNP.Pure.Tape.Pruning.all_widths
#print axioms PNP.Pure.Tape.Pruning.sufficient
#print axioms PNP.Pure.Tape.Pruning.all_lengths_iff
