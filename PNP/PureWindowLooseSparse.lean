import PNP.PureWindowLoose

/-!
# Arbitrarily slow growth on a cofinal collection of windows

The cap can be any nondecreasing unbounded function. For each prescribed
interval length f(a), the same length language and its complement have
local realizations on every window in [a, a+f(a)] for arbitrarily large a.
All sufficiently large such intervals defeat any given fixed frame.
This does not assert realizations on every window.
-/

namespace PNP.Pure.Tape.Window.Loose

open PNP.Pure.Tape.Uniform.Prefix
open PNP.Pure.Tape.Index

variable {c : Nat → Nat}

def Nondecreasing (c : Nat → Nat) := ∀ i j, i ≤ j → c i ≤ c j

def Unbounded (c : Nat → Nat) := ∀ k, ∃ b, k ≤ c b

def Further (c : Nat → Nat) (k j i : Nat) := j = i+1 ∧ ¬k ≤ c i

theorem accessible {k : Nat} (i d : Nat) (h : k ≤ c (i+d)) : Acc (Further c k) i := by
  induction d generalizing i with
  | zero => exact .intro i fun _ step => False.elim (step.2 h)
  | succ d ih =>
    refine .intro i fun j step => step.1.symm ▸ ih (i+1) ?_
    rw [Nat.succ_add]
    exact h

/-- Numerical thresholds are available without countable choice. -/
theorem thresholds (unbounded : Unbounded c) : ∃ u : Nat → Nat, ∀ k, k ≤ c (u k) :=
  have acc : ∀ k, Acc (Further c k) 0 :=
    fun k => (unbounded k).elim fun n h => accessible 0 n ((Nat.zero_add n).symm ▸ h)
  let selected : (k : Nat) → {n : Nat // k ≤ c n} := fun k =>
    Acc.rec (motive := fun _ _ => {n : Nat // k ≤ c n})
      (fun i _ ih => if ok : k ≤ c i then ⟨i,ok⟩ else ih (i+1) ⟨rfl,ok⟩) (acc k)
  ⟨fun k => (selected k).val,fun k => (selected k).property⟩

variable (u f : Nat → Nat)

def start (m : Nat) := m + u (m+4)

def markAt : Nat → Nat
  | 0 => 0
  | i+1 =>
    let a := start u (markAt i)
    a + f a + 1

theorem step_mark (i : Nat) : markAt u f i < markAt u f (i+1) :=
  Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

theorem mark_large (i : Nat) : i ≤ markAt u f i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih => exact Nat.lt_of_le_of_lt ih (step_mark u f i)

theorem mark_mono {i j : Nat} (h : i ≤ j) : markAt u f i ≤ markAt u f j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (step_mark u f _))

theorem mark_strict {i j : Nat} (h : i < j) : markAt u f i < markAt u f j :=
  Nat.lt_of_lt_of_le (step_mark u f i) (mark_mono u f h)

theorem mark_unique {i j : Nat} (e : markAt u f i = markAt u f j) : i = j :=
  (Nat.lt_trichotomy i j).elim (fun lt => False.elim (Nat.ne_of_lt (mark_strict u f lt) e))
    (fun h => h.elim id fun lt => False.elim (Nat.ne_of_lt (mark_strict u f lt) e.symm))

def payload (j n : Nat) :=
  withPair j fun tag _ => withPair tag fun i z =>
    if readBit z then Order.answers i n else !(Order.answers i n)

theorem at_tag (i t n : Nat) (z : Bool) :
    payload (pack (pack i (bit z)) t) n =
      (if z then Order.answers i n else !(Order.answers i n)) := by
  unfold payload
  rw [with_pack,with_pack,read_bit]

def sparse (n : Nat) : Bool :=
  Pure.any (fun j => decide (markAt u f j = n) && payload j n) (window n)

theorem sparse_at (i : Nat) :
    sparse u f (markAt u f i) = payload i (markAt u f i) :=
  bool_agree <| (any_iff _ _).trans
    ⟨fun hit => hit.elim fun j hj =>
      have pair := (and_bit _ _).mpr hj.2
      have same : j = i := mark_unique u f ((truth _).mp pair.1)
      (congrArg (fun k => payload k (markAt u f i)) same).symm.trans pair.2,
     fun yes => ⟨i,window_mem (mark_large u f i),(and_bit _ _).mp ⟨(truth _).mpr rfl,yes⟩⟩⟩

theorem between_marks {i n : Nat} (lo : markAt u f i < n) (hi : n < markAt u f (i+1)) :
    sparse u f n = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨j,_,value⟩ := (any_iff _ _).mp hit
  have atMark : markAt u f j = n := (truth _).mp ((and_bit _ _).mpr value).1
  exact (Nat.lt_or_ge i j).elim
    (fun lt => Nat.not_lt_of_ge (Nat.le_trans (mark_mono u f lt) (Nat.le_of_eq atMark)) hi)
    (fun le => Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_eq atMark.symm) (mark_mono u f le)) lo)

theorem sparse_signs : TwoSided (sparse u f) := by
  intro i t
  have late : ∀ z : Bool, t ≤ markAt u f (pack (pack i (bit z)) t) :=
    fun _ => Nat.le_trans (Nat.le_add_left _ _) (mark_large u f _)
  refine ⟨⟨_,late false,?_⟩,⟨_,late true,?_⟩⟩
  · intro eq
    exact Order.opposite _ (((sparse_at u f _).trans (at_tag i t _ false)).symm.trans eq)
  · exact (sparse_at u f _).trans (at_tag i t _ true)

def Wins (F : Family) (c : Nat → Nat) (s : Frame) (b : Nat) :=
  NFit (linear (c b)) (fun _ => 0) b F ∧ ¬DFit s b F

def Intervals (F : Family) (c f : Nat → Nat) :=
  ∀ s : Frame, ∀ t, ∃ a m, t ≤ a ∧ m+4 ≤ c a ∧
    Realized F m (a+f a) ∧ Realized (Order.complement F) m (a+f a) ∧
    ∀ b, a ≤ b → b ≤ a+f a →
      Wins F c s b ∧ Wins (Order.complement F) c s b

theorem sparse_intervals (mono : Nondecreasing c) (high : ∀ k, k ≤ c (u k)) :
    Intervals (language (sparse u f)) c f := by
  intro s t
  have both := (sparse_signs u f).misses
  obtain ⟨v,tv,cut⟩ := both.1.excludes_d s t
  obtain ⟨i,vi,cut'⟩ := both.2.excludes_d s v
  let m := markAt u f i
  let a := start u m
  have ia : i ≤ a := Nat.le_trans (mark_large u f _) (Nat.le_add_right _ _)
  have size : m+4 ≤ c a := Nat.le_trans (high _) (mono _ _ (Nat.le_add_left _ _))
  have localFit : Realized (language (sparse u f)) m (a+f a) :=
    from_prefix _ _ _ fun n lo hi => between_marks u f (i := i) lo (Nat.lt_succ_of_le hi)
  refine ⟨a,m,Nat.le_trans tv (Nat.le_trans vi ia),size,localFit,localFit.compl,?_⟩
  intro b lo hi
  have big := Nat.le_trans ia lo
  have cap := Nat.le_trans size (mono _ _ lo)
  exact ⟨⟨(localFit.fit cap).restrict (Poly.constant 0) hi,cut b (Nat.le_trans vi big)⟩,
    ⟨(localFit.compl.fit cap).restrict (Poly.constant 0) hi,cut' b big⟩⟩

theorem slow_cap (c f : Nat → Nat) (mono : Nondecreasing c) (large : Unbounded c) :
    ∃ T : Nat → Bool, let F := language T
      ¬InNP F ∧ ¬InNP (Order.complement F) ∧ Intervals F c f := by
  obtain ⟨u,high⟩ := thresholds large
  have both := (sparse_signs u f).misses
  exact ⟨sparse u f,both.1.outside,both.2.outside,sparse_intervals u f mono high⟩

theorem cofinal (c : Nat → Nat) (mono : Nondecreasing c) (large : Unbounded c) :
    ∃ F : Family, ¬InNP F ∧ ¬InNP (Order.complement F) ∧
      ∀ s : Frame, ∀ t, ∃ b, t ≤ b ∧ Wins F c s b ∧ Wins (Order.complement F) c s b := by
  obtain ⟨T,out,comp,blocks⟩ := slow_cap c (fun _ => 0) mono large
  refine ⟨language T,out,comp,?_⟩
  intro s t
  obtain ⟨a,_,late,_,_,_,both⟩ := blocks s t
  exact ⟨a,late,both a (Nat.le_refl _) (Nat.le_refl _)⟩

theorem requires_unbounded {F : Family} (h : ∀ s, ∃ b, Wins F c s b) : Unbounded c := by
  intro k
  obtain ⟨b,fit,no⟩ := h (linear k)
  refine ⟨b,Nat.le_of_not_lt fun low => no ?_⟩
  exact (zero_iff.mp fit).weaken ⟨Nat.le_of_lt low,fun _ => Nat.le_refl _⟩

theorem cofinal_iff (mono : Nondecreasing c) :
    Unbounded c ↔
      ∃ F : Family, ¬InNP F ∧ ¬InNP (Order.complement F) ∧
        ∀ s : Frame, ∀ t, ∃ b, t ≤ b ∧ Wins F c s b ∧ Wins (Order.complement F) c s b :=
  ⟨cofinal c mono,fun w => w.elim fun F h =>
    requires_unbounded (F := F) fun s => (h.2.2 s 0).elim fun b hb => ⟨b,hb.2.1⟩⟩

end PNP.Pure.Tape.Window.Loose

#print axioms PNP.Pure.Tape.Window.Loose.accessible
#print axioms PNP.Pure.Tape.Window.Loose.thresholds
#print axioms PNP.Pure.Tape.Window.Loose.step_mark
#print axioms PNP.Pure.Tape.Window.Loose.mark_large
#print axioms PNP.Pure.Tape.Window.Loose.mark_mono
#print axioms PNP.Pure.Tape.Window.Loose.mark_strict
#print axioms PNP.Pure.Tape.Window.Loose.mark_unique
#print axioms PNP.Pure.Tape.Window.Loose.at_tag
#print axioms PNP.Pure.Tape.Window.Loose.sparse_at
#print axioms PNP.Pure.Tape.Window.Loose.between_marks
#print axioms PNP.Pure.Tape.Window.Loose.sparse_signs
#print axioms PNP.Pure.Tape.Window.Loose.sparse_intervals
#print axioms PNP.Pure.Tape.Window.Loose.slow_cap
#print axioms PNP.Pure.Tape.Window.Loose.cofinal
#print axioms PNP.Pure.Tape.Window.Loose.requires_unbounded
#print axioms PNP.Pure.Tape.Window.Loose.cofinal_iff
