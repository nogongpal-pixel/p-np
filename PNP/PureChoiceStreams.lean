import PNP.PureWindowBit

/-!
# Finite choices and fixed frames

All the logical principles below are propositions, not assumptions of this
module. The equivalences concern arbitrary decreasing Boolean tests. In the
application the tests come from a finite roster of machines, a more restricted
setting. In particular we do not infer an omniscience principle from a
conclusion allowing a different polynomial-time machine.
-/

namespace PNP.Pure.Tape.Window.Choice

def LLPO : Prop :=
  ∀ a : Nat → Bool, (∀ i j, a i = true → a j = true → i = j) →
    (∀ n, a (n+n) = false) ∨ (∀ n, a (n+n+1) = false)

def Disjoint : Prop :=
  ∀ a b : Nat → Bool, (∀ i j, a i = true → b j = true → False) →
    (∀ n, a n = false) ∨ (∀ n, b n = false)

def Markov : Prop :=
  ∀ a : Nat → Bool, (¬ ¬ ∃ n, a n = true) → ∃ n, a n = true

def LPO : Prop :=
  ∀ a : Nat → Bool, (∀ n, a n = false) ∨ ∃ n, a n = true

theorem not_false (b : Bool) : (!b) = false ↔ b = true := by
  cases b
  · exact ⟨fun h => (nomatch h),fun h => (nomatch h)⟩
  · exact ⟨fun _ => rfl,fun _ => rfl⟩

/-- No hit at an index at most `n`. -/
def clearBit (a : Nat → Bool) (n : Nat) : Bool := !(Pure.any a (window n))

theorem clear_iff (a : Nat → Bool) (n : Nat) :
    clearBit a n = true ↔ ∀ j, j ≤ n → a j = false :=
  (invert_iff _).trans
    ⟨fun no j le => Bool.eq_false_iff.mpr (fun h =>
       no ((any_iff _ _).mpr ⟨j,window_mem le,h⟩)),
     fun h yes => ((any_iff _ _).mp yes).elim fun j hj =>
       Bool.eq_false_iff.mp (h j (in_window hj.1)) hj.2⟩

theorem hit_of_unclear {a : Nat → Bool} {n : Nat} (h : ¬clearBit a n = true) :
    ∃ j, j ≤ n ∧ a j = true :=
  ((any_iff _ _).mp ((not_false _).mp (Bool.eq_false_iff.mpr h))).elim
    fun j hj => ⟨j,in_window hj.1,hj.2⟩

theorem clear_down (a : Nat → Bool) {m n : Nat} (le : m ≤ n) (h : clearBit a n = true) :
    clearBit a m = true :=
  (clear_iff _ _).mpr fun j hj => (clear_iff _ _).mp h j (Nat.le_trans hj le)

def firstBit (a : Nat → Bool) : Nat → Bool
  | 0 => a 0
  | n+1 => a (n+1) && clearBit a n

theorem first_iff (a : Nat → Bool) (n : Nat) :
    firstBit a n = true ↔ a n = true ∧ ∀ j, j < n → a j = false := by
  cases n with
  | zero => exact ⟨fun h => ⟨h,fun j lo => (Nat.not_lt_zero j lo).elim⟩,fun h => h.1⟩
  | succ n =>
    exact (and_bit _ _).symm.trans
      ⟨fun h => ⟨h.1,fun j lo => (clear_iff _ _).mp h.2 j (Nat.le_of_lt_succ lo)⟩,
       fun h => ⟨h.1,(clear_iff _ _).mpr fun j le => h.2 j (Nat.succ_le_succ le)⟩⟩

theorem first_unique (a : Nat → Bool) {m n : Nat}
    (h : firstBit a m = true) (k : firstBit a n = true) : m = n := by
  have p := (first_iff _ _).mp h
  have q := (first_iff _ _).mp k
  exact (Nat.lt_trichotomy m n).elim
    (fun lt => (Bool.eq_false_iff.mp (q.2 m lt) p.1).elim)
    fun rest => rest.elim id (fun lt => (Bool.eq_false_iff.mp (p.2 n lt) q.1).elim)

theorem no_first_before (a : Nat → Bool) (n : Nat)
    (h : ∀ j, j ≤ n → firstBit a j = false) : clearBit a n = true := by
  induction n with
  | zero =>
    exact (clear_iff _ _).mpr fun _ le =>
      (Nat.eq_zero_of_le_zero le).symm ▸ h 0 (Nat.le_refl _)
  | succ n ih =>
    have prior := ih (fun j le => h j (Nat.le_succ_of_le le))
    have last : a (n+1) = false := Bool.eq_false_iff.mpr fun hit =>
      Bool.eq_false_iff.mp (h (n+1) (Nat.le_refl _)) ((and_bit _ _).mp ⟨hit,prior⟩)
    exact (clear_iff _ _).mpr fun j le => (Nat.lt_or_eq_of_le le).elim
      (fun lt => (clear_iff _ _).mp prior j (Nat.le_of_lt_succ lt))
      (fun eq => eq.symm ▸ last)

theorem no_first (a : Nat → Bool) (h : ∀ n, firstBit a n = false) : ∀ n, a n = false :=
  fun n => (clear_iff _ _).mp (no_first_before a n (fun j _ => h j)) n (Nat.le_refl _)

theorem first_before {a : Nat → Bool} {n : Nat} (hit : a n = true) :
    ∃ j, j ≤ n ∧ firstBit a j = true :=
  hit_of_unclear (n := n) fun no => Bool.eq_false_iff.mp
    ((clear_iff _ _).mp (no_first_before a n ((clear_iff _ _).mp no)) n (Nat.le_refl _)) hit

def weave : Nat → (Nat → Bool) → (Nat → Bool) → Bool
  | 0,a,_ => a 0
  | 1,_,b => b 0
  | n+2,a,b => weave n (fun i => a (i+1)) (fun i => b (i+1))

theorem weave_even (n : Nat) (a b : Nat → Bool) : weave (n+n) a b = a n := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [Nat.succ_add]
    exact ih (fun i => a (i+1)) (fun i => b (i+1))

theorem weave_odd (n : Nat) (a b : Nat → Bool) : weave (n+n+1) a b = b n := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [Nat.succ_add]
    exact ih (fun i => a (i+1)) (fun i => b (i+1))

theorem even_or_odd (i : Nat) : (∃ n, i = n+n) ∨ ∃ n, i = n+n+1 := by
  induction i with
  | zero => exact .inl ⟨0,rfl⟩
  | succ i ih =>
    exact ih.elim
      (fun even => even.elim fun n h => .inr ⟨n,congrArg Nat.succ h⟩)
      fun odd => odd.elim fun n h => .inl
        ⟨n+1,(congrArg Nat.succ h).trans (Nat.succ_add n (n+1)).symm⟩

theorem even_ne_odd (m n : Nat) : m+m ≠ n+n+1 := by
  induction m generalizing n with
  | zero => exact fun h => Nat.noConfusion h
  | succ m ih =>
    cases n with
    | zero =>
      intro h
      rw [Nat.succ_add] at h
      exact Nat.noConfusion (Nat.succ.inj h)
    | succ n =>
      intro h
      rw [Nat.succ_add m,Nat.succ_add n] at h
      exact ih n (Nat.succ.inj (Nat.succ.inj h))

theorem disjoint_iff : Disjoint ↔ LLPO := by
  constructor
  · intro split a single
    exact split (fun n => a (n+n)) (fun n => a (n+n+1))
      fun i j hi hj => even_ne_odd i j (single _ _ hi hj)
  · intro llpo a b apart
    let w := fun i => weave i (firstBit a) (firstBit b)
    have ev (i : Nat) : w (i+i) = firstBit a i := weave_even i _ _
    have od (i : Nat) : w (i+i+1) = firstBit b i := weave_odd i _ _
    have mixed (i j : Nat) (h : w (i+i) = true) (k : w (j+j+1) = true) : False :=
      apart i j ((first_iff _ _).mp ((ev i).symm.trans h)).1
        ((first_iff _ _).mp ((od j).symm.trans k)).1
    have single : ∀ i j, w i = true → w j = true → i = j := by
      intro i j h k
      rcases even_or_odd i with ⟨s,rfl⟩|⟨s,rfl⟩ <;>
        rcases even_or_odd j with ⟨t,rfl⟩|⟨t,rfl⟩
      · exact congrArg (fun n => n+n)
          (first_unique a ((ev s).symm.trans h) ((ev t).symm.trans k))
      · exact (mixed s t h k).elim
      · exact (mixed t s k h).elim
      · exact congrArg (fun n => n+n+1)
          (first_unique b ((od s).symm.trans h) ((od t).symm.trans k))
    exact (llpo w single).elim
      (fun h => .inl (no_first a (fun i => (ev i).symm.trans (h i))))
      (fun h => .inr (no_first b (fun i => (od i).symm.trans (h i))))


end PNP.Pure.Tape.Window.Choice

#print axioms PNP.Pure.Tape.Window.Choice.not_false
#print axioms PNP.Pure.Tape.Window.Choice.clear_iff
#print axioms PNP.Pure.Tape.Window.Choice.hit_of_unclear
#print axioms PNP.Pure.Tape.Window.Choice.clear_down
#print axioms PNP.Pure.Tape.Window.Choice.first_iff
#print axioms PNP.Pure.Tape.Window.Choice.first_unique
#print axioms PNP.Pure.Tape.Window.Choice.no_first_before
#print axioms PNP.Pure.Tape.Window.Choice.no_first
#print axioms PNP.Pure.Tape.Window.Choice.first_before
#print axioms PNP.Pure.Tape.Window.Choice.weave_even
#print axioms PNP.Pure.Tape.Window.Choice.weave_odd
#print axioms PNP.Pure.Tape.Window.Choice.even_or_odd
#print axioms PNP.Pure.Tape.Window.Choice.even_ne_odd
#print axioms PNP.Pure.Tape.Window.Choice.disjoint_iff
