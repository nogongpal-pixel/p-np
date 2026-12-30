import PNP.PurePadding

/-!
# A clock-zero permutation already suffices

Only two controls can move, both immediately halting. The switch
itself may use the entire external table. It has no assumed uniform
time bound. This separation of costs is essential.
-/

namespace PNP.Pure.Tape.Order

open PNP.Pure.Tape.Index Uniform

variable {π : Nat → Nat}

def zeroRule (s : Rows) (a : Table) (k : Nat) :=
  withPair k fun depth r =>
    match depth with
    | 0 => withPair r fun tag _ => withPair tag fun i b =>
      if readBit b then !(a i (pack (s.code false) k)) else a i (pack (s.code false) k)
    | _+1 => false

def zeroSlot (s : Rows) (i : Nat) (b : Bool) (t : Nat) :=
  pack (s.code false) (pack 0 (pack (pack i (bit b)) t))

theorem zero_late (s : Rows) (i : Nat) (b : Bool) (t : Nat) : t ≤ zeroSlot s i b t :=
  Nat.le_trans (Nat.le_add_left _ _)
    (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _))

theorem assigned (s : Rows) (a : Table) (i : Nat) (b : Bool) (t : Nat) :
    let n := zeroSlot s i b t
    flipAt (reorder s (zeroRule s a)) n = !(if b then !(a i n) else a i n) := by
  let k := pack 0 (pack (pack i (bit b)) t)
  have eq : zeroRule s a k = (if b then !(a i (pack (s.code false) k))
      else a i (pack (s.code false) k)) := by
    unfold zeroRule
    unfold k
    rw [with_pack]
    change (withPair (pack (pack i (bit b)) t) fun tag _ =>
      withPair tag fun j c => if readBit c then !(a j (pack (s.code false) k))
        else a j (pack (s.code false) k)) = _
    rw [with_pack, with_pack, read_bit]
  exact congrArg Bool.not ((reading s (zeroRule s a) k _ (zeros _)).trans eq)

theorem stress_zero (s : Rows) (a : Table) : Stresses (reorder s (zeroRule s a)) a := by
  intro i t
  refine ⟨⟨zeroSlot s i false t,zero_late s i false t,?_⟩,
    ⟨zeroSlot s i true t,zero_late s i true t,?_⟩⟩
  · intro same
    exact opposite _ ((assigned s a i false t).symm.trans same)
  · exact (assigned s a i true t).trans (involution _).symm

def OnlyZero (π : Nat → Nat) :=
  ∀ i, π i ≠ i → Good i ∧ (limit i = fun _ => 0) ∧
    ∃ b : Bool, ∀ n (x : Word n), listing i n x = b ∧ listing (π i) n x = !b

theorem if_changed (s : Rows) (c k : Nat) (diff : exchange s c ≠ c) :
    Good (pack c k) ∧ ∃ b : Bool, ∀ n (x : Word n),
      listing (pack c k) n x = b ∧ listing (pack (exchange s c) k) n x = !b := by
  by_cases h : c = s.code false
  · subst c
    rw [exchange_zero]
    exact ⟨s.good false k,false,fun n x => ⟨s.bit false k n x,s.bit true k n x⟩⟩
  by_cases u : c = s.code true
  · subst c
    rw [exchange_one]
    exact ⟨s.good true k,true,fun n x => ⟨s.bit true k n x,s.bit false k n x⟩⟩
  exact False.elim (diff (exchange_other s h u))

theorem zero_when_true (s : Rows) (a : Table) (k : Nat) (h : zeroRule s a k = true) :
    clock k = fun _ => 0 := by
  unfold zeroRule withPair at h
  unfold clock withPair
  generalize Tape.Index.unpack k = v at *
  rcases v with ⟨i,j⟩
  cases i with
  | zero => rfl
  | succ => exact nomatch h

theorem only_zero (s : Rows) (a : Table) : OnlyZero (reorder s (zeroRule s a)) := by
  intro i
  obtain ⟨c,k,eq⟩ : ∃ c k, i = pack c k :=
    ⟨_,_,(pack_unpack i).symm⟩
  subst i
  rw [reorder_at,limit_pack]
  cases u : zeroRule s a k with
  | false => exact fun no => False.elim (no rfl)
  | true =>
    intro diff
    have ne : exchange s c ≠ c := fun eq => diff (congrArg (fun z => pack z k) eq)
    obtain ⟨ok,flip⟩ := if_changed s c k ne
    exact ⟨ok,zero_when_true s a k u,flip⟩

theorem zero_barrier :
    ∃ π, Preserves π ∧ OnlyZero π ∧ Small (diag π) ∧ Collisions (diag π) ∧
      NotEventually (diag π) ∧ NotEventually (complement (diag π)) := by
  have ok := preserves rows (zeroRule rows answers)
  exact ⟨_,ok,only_zero rows answers,zero_size _,terminal_conflicts ok,
    mismatches (stress_zero rows answers)⟩

end PNP.Pure.Tape.Order

#print axioms PNP.Pure.Tape.Order.zero_late
#print axioms PNP.Pure.Tape.Order.assigned
#print axioms PNP.Pure.Tape.Order.stress_zero
#print axioms PNP.Pure.Tape.Order.if_changed
#print axioms PNP.Pure.Tape.Order.zero_when_true
#print axioms PNP.Pure.Tape.Order.only_zero
#print axioms PNP.Pure.Tape.Order.zero_barrier
