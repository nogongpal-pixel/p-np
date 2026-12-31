import PNP.PureTraceForced

/-!
# A final sweep over duplicated data

The hypotheses specify a few transitions of a fixed machine. They leave
the entire preceding computation unrestricted. Starting at cell zero,
the sweep reads pairs in order. A first copy changed from zero to one
with the second copy unchanged forces absorbing rejection.
-/

namespace PNP.Pure.Tape.TraceBound

variable {Q Γ : Type}

structure Comparator (M : Machine Q Γ) where
  beginPair : Q
  second : Bool → Q
  letter : Bool → Γ
  marker : Γ
  failure : Q
  success : Q
  start : ∀ b, M.rule beginPair (letter b) = ⟨second b,letter b,.right⟩
  repeatPair : ∀ b, M.rule (second b) (letter b) = ⟨beginPair,letter b,.right⟩
  differ : M.rule (second true) (letter false) = ⟨failure,letter false,.stay⟩
  finish : M.rule beginPair marker = ⟨success,marker,.stay⟩
  fail_stop : M.halted failure = true
  pass_stop : M.halted success = true
  fail_bit : M.accept failure = false
  pass_bit : M.accept success = true

variable {M : Machine Q Γ} (A : Comparator M)
variable {c : Config Q Γ} {q : Q} {i j e : Nat} {a : Γ}

def Aligned (c : Config Q Γ) (i : Nat) :=
  let v := future M c (i*2)
  v.state = A.beginPair ∧ v.head = i*2 ∧
    ∀ u, i*2 ≤ u → v.cells u = c.cells u

def Duplicated (c : Config Q Γ) (i : Nat) (b : Bool) :=
  c.cells (i*2) = A.letter b ∧ c.cells (i*2+1) = A.letter b

theorem read_rule (M : Machine Q Γ) (state : c.state = q) (pos : c.head = i)
    (cell : c.cells i = a) :
    (M.step c).state = (M.rule q a).next ∧
      (M.step c).head = advance i (M.rule q a).move := by
  have rule := congr (congrArg M.rule state) ((congrArg c.cells pos).trans cell)
  exact ⟨congrArg Instruction.next rule,congr (congrArg advance pos)
    (congrArg Instruction.move rule)⟩

theorem keep_later (M : Machine Q Γ) (pos : c.head = i) (lt : i < j) :
    (M.step c).cells j = c.cells j :=
  Universal.TableauProof.untouched M c
    (fun eq => Nat.ne_of_lt lt (pos.symm.trans eq.symm))

theorem first_read {b : Bool} (aligned : Aligned A c i)
    (first : c.cells (i*2) = A.letter b) :
    let v := future M c (i*2+1)
    v.state = A.second b ∧ v.head = i*2+1 ∧
      ∀ u, i*2+1 ≤ u → v.cells u = c.cells u := by
  have seen := read_rule M aligned.1 aligned.2.1
    ((aligned.2.2 _ (Nat.le_refl _)).trans first)
  rw [A.start] at seen
  exact ⟨seen.1,seen.2,fun u lt =>
    (keep_later M aligned.2.1 lt).trans (aligned.2.2 u (Nat.le_of_lt lt))⟩

theorem pair_step {b : Bool} (aligned : Aligned A c i) (pair : Duplicated A c i b) :
    Aligned A c (i+1) := by
  have mid := first_read A aligned pair.1
  have seen := read_rule M mid.1 mid.2.1 ((mid.2.2 _ (Nat.le_refl _)).trans pair.2)
  rw [A.repeatPair] at seen
  unfold Aligned
  rw [Nat.succ_mul]
  exact ⟨seen.1,seen.2,fun u lt =>
    (keep_later M mid.2.1 lt).trans (mid.2.2 u (Nat.le_of_lt lt))⟩

theorem scan_pairs (state : c.state = A.beginPair) (pos : c.head = 0)
    (pairs : ∀ i, i < e → ∃ b, Duplicated A c i b) : Aligned A c e := by
  induction e with
  | zero => exact ⟨state,pos,fun _ _ => rfl⟩
  | succ e ih =>
    obtain ⟨b,pair⟩ := pairs e (Nat.lt_succ_self _)
    exact pair_step A (ih (fun i hi => pairs i (Nat.lt_succ_of_lt hi))) pair

theorem persistent (M : Machine Q Γ) (state : (future M c i).state = q)
    (halt : M.halted q = true) (le : i ≤ j) : (future M c j).state = q := by
  induction le with
  | refl => exact state
  | @step j _ ih =>
    let v := future M c j
    have use := congrArg (fun w => M.rule w (v.cells v.head)) ih
    exact congrArg Instruction.next (use.trans (M.absorbing q halt _))

theorem reject_split (aligned : Aligned A c e)
    (first : c.cells (e*2) = A.letter true) (second : c.cells (e*2+1) = A.letter false)
    (time : e*2+2 ≤ j) : M.accept (future M c j).state = false := by
  have mid := first_read A aligned first
  have seen := read_rule M mid.1 mid.2.1 ((mid.2.2 _ (Nat.le_refl _)).trans second)
  rw [A.differ] at seen
  have bad : (future M c (e*2+2)).state = A.failure := seen.1
  exact (congrArg M.accept (persistent M bad A.fail_stop time)).trans A.fail_bit

theorem accept_marker (aligned : Aligned A c e) (stop : c.cells (e*2) = A.marker)
    (time : e*2 < j) : M.accept (future M c j).state = true := by
  have seen := read_rule M aligned.1 aligned.2.1
    ((aligned.2.2 _ (Nat.le_refl _)).trans stop)
  rw [A.finish] at seen
  have yes : (future M c (e*2+1)).state = A.success := seen.1
  exact (congrArg M.accept (persistent M yes A.pass_stop time)).trans A.pass_bit


end PNP.Pure.Tape.TraceBound

#print axioms PNP.Pure.Tape.TraceBound.read_rule
#print axioms PNP.Pure.Tape.TraceBound.keep_later
#print axioms PNP.Pure.Tape.TraceBound.first_read
#print axioms PNP.Pure.Tape.TraceBound.pair_step
#print axioms PNP.Pure.Tape.TraceBound.scan_pairs
#print axioms PNP.Pure.Tape.TraceBound.persistent
#print axioms PNP.Pure.Tape.TraceBound.reject_split
#print axioms PNP.Pure.Tape.TraceBound.accept_marker
