import PNP.PurePruneCore

/-!
# Two widths with a fixed difference

One verifier must work for widths n and n+d. An even difference 2k
imposes the extension property at distance k. An odd difference makes
the two total lengths distinguishable by parity.
-/

namespace PNP.Pure.Tape.Pruning

open Window

def StepAt (F : Family) (k : Nat) :=
  ∀ n (x : Word n), F n x ↔ ∃ z : Word k, F (n+k) (append x z)

def PairAt (F : Family) (d : Nat) :=
  ∃ V, InP V ∧ ∀ n (x : Word n), (F n x ↔ Replies V x n) ∧
    (F n x ↔ Replies V x (n+d))

variable {F V : Family} {n : Nat}

theorem shift (n k : Nat) : n+(k+k) = k+(n+k) :=
  (Nat.add_assoc n k k).symm.trans
    ((congrArg (fun j => j+k) (Nat.add_comm n k)).trans (Nat.add_assoc k n k))

theorem shifted (h : InP V)
    (at_n : ∀ l (u : Word l), F l u ↔ Replies V u l) (x : Word n) (k : Nat) :
    Replies V x (n+(k+k)) ↔ ∃ z : Word k, F (n+k) (append x z) := by
  rw [shift]
  exact bridge h at_n x k

theorem pair_even (k : Nat) :
    PairAt F (k+k) ↔ AtWidth F (fun n => n) ∧ StepAt F k := by
  constructor
  · rintro ⟨V, h, spec⟩
    have at_n : ∀ n (x : Word n), F n x ↔ Replies V x n := fun n x => (spec n x).1
    exact ⟨⟨V, h, at_n⟩, fun n x => (spec n x).2.trans (shifted h at_n x k)⟩
  · rintro ⟨⟨V, h, at_n⟩, p⟩
    exact ⟨V, h, fun n x => ⟨at_n n x, (p n x).trans (shifted h at_n x k).symm⟩⟩

theorem total_odd (n k : Nat) : ¬even (n+(n+(k+k+1))) := by
  change ¬even (n+(n+(k+k))+1)
  rw [shift n k, ← Nat.add_assoc n k]
  exact double_odd (n+k)

theorem pair_odd (k : Nat) : PairAt F (k+k+1) ↔ AtWidth F (fun n => n) := by
  constructor
  · rintro ⟨V, h, spec⟩
    exact ⟨V, h, fun n x => (spec n x).1⟩
  · intro w
    obtain ⟨W, g, long⟩ := (Constant.at_plus (fun n => n) (k+k+1)).mpr w
    obtain ⟨V, h, short⟩ := w
    refine ⟨dispatch V W, dispatch_p h g, ?_⟩
    intro n x
    constructor
    · exact (short n x).trans (lift_exists fun y =>
        (dispatch_even V W (append x y) (double_even n)).symm)
    · exact (long n x).trans (lift_exists fun y =>
        (dispatch_odd V W (append x y) (total_odd n k)).symm)

def rootOnly : Family := fun l _ => 0 = l

theorem root_p : InP rootOnly :=
  Cursor.Holds.closed (Cursor.number Cursor.emptyCtx 0).endAt

theorem root_width : AtWidth rootOnly (fun n => n) := by
  refine ⟨rootOnly, root_p, ?_⟩
  intro n x
  change 0 = n ↔ ∃ _ : Word n, 0 = n+n
  constructor
  · intro h
    subst n
    exact ⟨fun _ => false, rfl⟩
  · rintro ⟨_, h⟩
    exact Nat.le_antisymm (Nat.zero_le _) (Nat.le_trans (Nat.le_add_right _ n) (Nat.le_of_eq h.symm))

theorem root_not_all : ¬AllLengths rootOnly := by
  intro a
  obtain ⟨_, p⟩ := a.necessary
  obtain ⟨_, hit⟩ := (p 0 (fun _ => false) 1).mp rfl
  exact Nat.ne_of_lt (Nat.zero_lt_succ 0) hit

theorem odd_insufficient (k : Nat) : PairAt rootOnly (k+k+1) ∧ ¬AllLengths rootOnly :=
  ⟨(pair_odd k).mpr root_width, root_not_all⟩

end PNP.Pure.Tape.Pruning

#print axioms PNP.Pure.Tape.Pruning.shift
#print axioms PNP.Pure.Tape.Pruning.shifted
#print axioms PNP.Pure.Tape.Pruning.pair_even
#print axioms PNP.Pure.Tape.Pruning.total_odd
#print axioms PNP.Pure.Tape.Pruning.pair_odd
#print axioms PNP.Pure.Tape.Pruning.root_p
#print axioms PNP.Pure.Tape.Pruning.root_width
#print axioms PNP.Pure.Tape.Pruning.root_not_all
#print axioms PNP.Pure.Tape.Pruning.odd_insufficient
