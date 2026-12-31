import PNP.PureAntiDamage

/-!
# Starting the invariant after an exact prefix

A suffix certificate can spend k+1 modes on the continuation after
time u. The actual prefix needs only u additional modes. No uniform
algorithm for finding either description is assumed.
-/

namespace PNP.Pure.Tape.TraceBound.Anti

set_option genInjectivity false

open Universal Universal.TableauProof PNP.Pure.Tape.Index

variable {Q Γ A : Type} {n L k u t R : Nat} {x : Word n} {M : Machine Q Γ}

def ScanAt (M : Machine Q Γ) (x : Word n) (u : Nat) (s : Q) (h : Nat) (a : Γ) :=
  (M.after x u).state = s ∧ (M.after x u).head = h ∧ (M.after x u).cells h = a

theorem unchanged_scan {s : Q} {h : Nat} {a : Γ}
    (atU : ScanAt M x u s h a) (stay : M.rule s a = ⟨s,a,.stay⟩) (late : u ≤ t) :
    ScanAt M x t s h a := by
  induction late with
  | refl => exact atU
  | @step j _ ih =>
    have seen := read_rule M ih.1 ih.2.1 ih.2.2
    rw [stay] at seen
    let c := M.after x j
    have same := congr (congrArg M.rule ih.1)
      ((congrArg c.cells ih.2.1).trans ih.2.2)
    exact ⟨seen.1,seen.2,(congrArg (M.step c).cells ih.2.1.symm).trans
      ((changed M c).trans (congrArg Instruction.write (same.trans stay)))⟩

theorem quiet_scan (stop : M.halted (M.after x t).state = true) (no : M.result x t = false)
    (u : Nat) : let c := M.after x u
                Quiet M c.state (c.cells c.head) := by
  intro c yes stay
  have atU : ScanAt M x u c.state c.head (c.cells c.head) := ⟨rfl,rfl,rfl⟩
  have same : (M.after x t).state = c.state := by
    rcases Nat.le_total u t with early | late
    · exact (unchanged_scan atU stay early).1
    · exact (M.stable x stop late).symm
  exact Bool.false_ne_true (no.symm.trans ((congrArg M.accept same).trans yes))

structure Segment (M : Machine Q Γ) (x : Word n) (L u k : Nat) (A : Type) where
  rank : A → Nat
  fits : ∀ v, rank v ≤ k
  injects : ∀ v w, rank v = rank w → v = w
  root : A
  zero : rank root = 0
  onRow : A → Q → Nat → Prop
  possible : A → Q → Nat → Nat → Γ → Prop
  base : onRow root (M.after x u).state (M.after x u).head
  given : ∀ i, i ≤ L → possible root (M.after x u).state (M.after x u).head i
    ((M.after x u).cells i)
  good : ∀ v s h a, h ≤ L → onRow v s h → possible v s h h a → Quiet M s a
  step : ∀ v s h a, h ≤ L → onRow v s h → possible v s h h a →
    ∀ j, j ≤ L → Motion L h (direction (M.rule s a).move) j →
      ∃ w, onRow w (M.rule s a).next j ∧
        possible w (M.rule s a).next j h (M.rule s a).write ∧
        ∀ i, i ≤ L → (i ≠ h ∨ h = L) → ∀ b, possible v s h i b →
          possible w (M.rule s a).next j i b

variable (E : Segment M x L (u+1) k A)

def addRank : Option A → Nat
  | none => 0
  | some a => E.rank a + 1

def addRows : Option A → Q → Nat → Prop
  | none, s, h => s = (M.after x u).state ∧ h = (M.after x u).head
  | some v, s, h => E.onRow v s h

def addCells : Option A → Q → Nat → Nat → Γ → Prop
  | none, _, _, i, a => a = (M.after x u).cells i
  | some v, s, h, i, a => E.possible v s h i a

def prepend (early : u < L) (quiet : let c := M.after x u
                                    Quiet M c.state (c.cells c.head)) :
    Segment M x L u (k+1) (Option A) where
  rank := addRank E
  fits := fun
    | none => Nat.zero_le _
    | some v => Nat.succ_le_succ (E.fits v)
  injects := by
    intro v w eq
    cases v with
    | none => cases w <;> first | rfl | nomatch eq
    | some a =>
      cases w with
      | none => nomatch eq
      | some b => exact congrArg some (E.injects a b (Nat.succ.inj eq))
  root := none
  zero := rfl
  onRow := addRows E
  possible := addCells E
  base := ⟨rfl,rfl⟩
  given := fun _ _ => rfl
  good := by
    intro v s h a hh here has
    cases v with
    | some v => exact E.good v s h a hh here has
    | none =>
      change s = _ ∧ h = _ at here
      change a = (M.after x u).cells h at has
      rw [has,here.1,here.2]
      exact quiet
  step := by
    intro v s h a hh here has j hj move
    cases v with
    | some v =>
      obtain ⟨w,start,put,keep⟩ := E.step v s h a hh here has j hj move
      exact ⟨some w,start,put,keep⟩
    | none =>
      let c := M.after x u
      change s = c.state ∧ h = c.head at here
      change a = c.cells h at has
      obtain ⟨st,hd⟩ := here
      subst s h a
      have low : c.head < L := Nat.lt_of_le_of_lt (M.drift x u) early
      have dest : j = (M.step c).head :=
        move.elim (fun right => (move_iff _).mp right)
          (fun far => (Nat.ne_of_lt low far.1).elim)
      subst j
      refine ⟨some E.root,E.base,?_,?_⟩
      · have written := E.given c.head hh
        change E.possible E.root (M.step c).state (M.step c).head c.head ((M.step c).cells c.head)
          at written
        rw [changed M c] at written
        exact written
      · intro i hi diff b old
        have ne := diff.elim id (fun far => (Nat.ne_of_lt low far).elim)
        have saved := E.given i hi
        change E.possible E.root (M.step c).state (M.step c).head i ((M.step c).cells i)
          at saved
        change b = c.cells i at old
        rw [untouched M c ne,←old] at saved
        exact saved

theorem extend_segment (stop : M.halted (M.after x t).state = true)
    (no : M.result x t = false) (room : u+k ≤ L) (D : Segment M x L u k A) :
    ∃ B : Type, Nonempty (Region M x L B) := by
  induction u generalizing k A with
  | zero =>
    rw [Nat.zero_add] at room
    exact ⟨A,⟨⟨D.rank,fun v => Nat.le_trans (D.fits v) room,D.injects,D.root,D.zero,
      D.onRow,D.possible,D.base,D.given,D.good,D.step⟩⟩⟩
  | succ j ih =>
    have low := Nat.le_trans (Nat.le_add_right _ _) room
    rw [Nat.succ_add] at room
    exact ih room (prepend D low (quiet_scan stop no j))

theorem no_segment (legal : Legal M R) (read : Starts (code M R) x)
    (ok : DiagonalTime.CorrectAt M fixed x t) (room : u+k ≤ n+n) :
    ¬Nonempty (Segment M x (n+n) u k A) := by
  rintro ⟨D⟩
  obtain ⟨_,region⟩ := extend_segment ok.1 (fixed_lower M legal read ok).1 room D
  exact no_region legal read ok region

end PNP.Pure.Tape.TraceBound.Anti

#print axioms PNP.Pure.Tape.TraceBound.Anti.unchanged_scan
#print axioms PNP.Pure.Tape.TraceBound.Anti.quiet_scan
#print axioms PNP.Pure.Tape.TraceBound.Anti.extend_segment
#print axioms PNP.Pure.Tape.TraceBound.Anti.no_segment
