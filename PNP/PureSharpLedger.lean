import PNP.PureSharpSensitivity

/-!
# Accounting for the support and the second use of a wire

The first list determines the output. The second list must contain
every wire sensitive at two anchors that disagree on that wire. The
two lists are separate, and neither is required to have no repetitions.
-/

namespace PNP.Pure.Tape.TraceBound.Sharp

open Hostile

structure Ledger (W : Type) where
  support : List W
  extra : List W

variable {W : Type}

def Ledger.cost (b : Ledger W) := b.support.length + b.extra.length

def Ledger.old (b : Ledger (Option W)) : Ledger W :=
  ⟨oldPins b.support,oldPins b.extra⟩

def Ledger.Carry (b c : Ledger W) :=
  (∀ i, i ∈ b.support → i ∈ c.support) ∧
  (∀ i, i ∈ b.extra → i ∈ c.extra)

theorem Ledger.old_cost (b : Ledger (Option W)) : b.old.cost ≤ b.cost :=
  Nat.add_le_add (old_bound _) (old_bound _)

theorem Ledger.usable (l : List (Option W)) (live : none ∈ l) :
    (oldPins l).length + 1 ≤ l.length :=
  (used_or_absent l).elim id (fun absent => (absent live).elim)

theorem Ledger.spare (b : Ledger (Option W)) (live : none ∈ b.support) (i : W) :
    ∃ c : Ledger W, c.cost + 1 ≤ b.cost ∧ b.old.Carry c ∧
      (none ∈ b.extra → i ∈ c.extra) := by
  have support := usable _ live
  cases used_or_absent b.extra with
  | inl short =>
    refine ⟨⟨b.old.support,i::b.old.extra⟩,?_,⟨fun _ h => h,fun _ h => .tail _ h⟩,
      fun _ => .head _⟩
    have le := Nat.add_le_add support short
    rw [Nat.succ_add] at le
    exact le
  | inr absent =>
    have le := Nat.add_le_add support (old_bound b.extra)
    rw [Nat.succ_add] at le
    exact ⟨b.old,le,⟨fun _ h => h,fun _ h => h⟩,fun mem => (absent mem).elim⟩

theorem Ledger.trans {a b c : Ledger W} (h : a.Carry b) (g : b.Carry c) : a.Carry c :=
  ⟨fun i mem => g.1 i (h.1 i mem),fun i mem => g.2 i (h.2 i mem)⟩

theorem Ledger.pay [DecidableEq W] (b : Ledger W) (i : W) :
    ∃ c : Ledger W, c.cost = b.cost + 1 ∧ b.Carry c ∧ i ∈ c.support ∧
      (i ∈ b.support → i ∈ c.extra) := by
  cases Arity.either_mem i b.support with
  | inl mem =>
    exact ⟨⟨b.support,i::b.extra⟩,rfl,⟨fun _ h => h,fun _ h => .tail _ h⟩,mem,fun _ => .head _⟩
  | inr absent =>
    exact ⟨⟨i::b.support,b.extra⟩,Nat.succ_add _ _,⟨fun _ h => .tail _ h,fun _ h => h⟩,
      .head _,fun mem => (absent mem).elim⟩

theorem Ledger.gate [DecidableEq W] (b : Ledger (Option W)) (i j k : W)
    (live : none ∈ b.support) :
    ∃ c : Ledger W, c.cost ≤ b.cost + 1 ∧ b.old.Carry c ∧
      i ∈ c.support ∧ j ∈ c.support ∧
      (i ∈ b.old.support → i ∈ c.extra) ∧
      (j ∈ b.old.support → j ∈ c.extra) ∧
      (none ∈ b.extra → k ∈ c.extra) := by
  obtain ⟨u,saved,base,slot⟩ := b.spare live k
  obtain ⟨v,first,left,pi,oldI⟩ := u.pay i
  obtain ⟨c,last,right,pj,oldJ⟩ := v.pay j
  refine ⟨c,?_,trans (trans base left) right,right.1 i pi,pj,
    fun mem => right.2 i (oldI (base.1 i mem)),
    fun mem => oldJ (left.1 j (base.1 j mem)),
    fun mem => right.2 k (left.2 k (slot mem))⟩
  rw [last,first]
  exact Nat.succ_le_succ saved

theorem Ledger.invert [DecidableEq W] (b : Ledger (Option W)) (i : W)
    (live : none ∈ b.support) :
    ∃ c : Ledger W, c.cost ≤ b.cost ∧ b.old.Carry c ∧
      i ∈ c.support ∧ (i ∈ b.old.support → i ∈ c.extra) ∧
      (none ∈ b.extra → i ∈ c.extra) := by
  obtain ⟨u,saved,base,slot⟩ := b.spare live i
  obtain ⟨c,price,step,liveI,oldI⟩ := u.pay i
  refine ⟨c,?_,trans base step,liveI,fun mem => oldI (base.1 i mem),
    fun mem => step.2 i (slot mem)⟩
  exact Nat.le_trans (Nat.le_of_eq price) saved

end PNP.Pure.Tape.TraceBound.Sharp

#print axioms PNP.Pure.Tape.TraceBound.Sharp.Ledger.old_cost
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Ledger.usable
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Ledger.spare
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Ledger.trans
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Ledger.pay
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Ledger.gate
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Ledger.invert
