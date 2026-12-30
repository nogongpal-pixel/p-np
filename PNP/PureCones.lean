import PNP.PureVerifier

/-!
# Monotone tests for collections of upper and lower cones

A positive certificate a covers all x above a. The negative dual
certificate b covers all x below b. Only construction of the tests
is charged. The lists themselves can be chosen nonuniformly.
-/

namespace PNP.Pure.Cone

open Tape

variable {W : Type} {s m n : Nat}

def above (a : Input W) : List W → Input W → Bool
  | [], _ => true
  | i :: is, x => above a is x && (!a i || x i)

def outside (a : Input W) : List W → Input W → Bool
  | [], _ => false
  | i :: is, x => outside a is x || (!a i && x i)

theorem above_test (a : Input W) (l : List W) :
    Test l.length (fun x => above a l x = true) := by
  induction l with
  | nil => exact .lit true
  | cons i is ih =>
    have wire : Test 0 (fun x => (!a i || x i) = true) := by
      cases eq : a i with
      | false => exact .lit true
      | true => exact .pin i
    exact (ih.both wire).agree (fun _ => and_bit _ _)

theorem outside_test (a : Input W) (l : List W) :
    Test l.length (fun x => outside a l x = true) := by
  induction l with
  | nil => exact .lit false
  | cons i is ih =>
    have wire : Test 0 (fun x => (!a i && x i) = true) := by
      cases eq : a i with
      | false => exact .pin i
      | true => exact .lit false
    exact (ih.either wire).agree (fun _ => or_bit _ _)

theorem imp_bit (u v : Bool) : (!u || v) = true ↔ (u = true → v = true) := by
  cases u <;> cases v <;> decide

theorem no_bit (u v : Bool) : (!v && u) = false ↔ (u = true → v = true) := by
  cases u <;> cases v <;> decide

theorem or_false (u v : Bool) : (u || v) = false ↔ u = false ∧ v = false := by
  cases u <;> cases v <;> decide

theorem and_false (u v : Bool) : (u && v) = false ↔ u = false ∨ v = false := by
  cases u <;> cases v <;> decide

theorem every {P : W → Prop} {i : W} {l : List W} :
    ((∀ j ∈ l, P j) ∧ P i) ↔ ∀ j ∈ i :: l, P j :=
  ⟨fun h j m => by
     cases m with
     | head => exact h.2
     | tail _ mem => exact h.1 j mem,
   fun h => ⟨fun j m => h j (.tail _ m), h i (.head _)⟩⟩

theorem upward (a x : Input W) (l : List W) :
    above a l x = true ↔ ∀ i ∈ l, a i = true → x i = true := by
  induction l with
  | nil => exact ⟨fun _ _ h => (nomatch h), fun _ => rfl⟩
  | cons i is ih =>
    exact (and_bit _ _).symm.trans <| Iff.trans
      (Iff.intro (And.imp ih.mp (imp_bit _ _).mp) (And.imp ih.mpr (imp_bit _ _).mpr))
      every

theorem downward (a x : Input W) (l : List W) :
    outside a l x = false ↔ ∀ i ∈ l, x i = true → a i = true := by
  induction l with
  | nil => exact ⟨fun _ _ h => (nomatch h), fun _ => rfl⟩
  | cons i is ih =>
    exact (or_false _ _).trans <| Iff.trans
      (Iff.intro (And.imp ih.mp (no_bit _ _).mp) (And.imp ih.mpr (no_bit _ _).mpr))
      every

theorem above_iff (a x : Word n) : above a (positions n) x = true ↔ Sub a x :=
  (upward _ _ _).trans ⟨fun h i => h i (positions_all n i), fun h i _ => h i⟩

theorem outside_iff (a x : Word n) : outside a (positions n) x = false ↔ Sub x a :=
  (downward _ _ _).trans ⟨fun h i => h i (positions_all n i), fun h i _ => h i⟩

def positive : Batch (Fin n) → Word n → Bool
  | [], _ => false
  | a :: as, x => positive as x || above a (positions n) x

def negative : Batch (Fin n) → Word n → Bool
  | [], _ => true
  | a :: as, x => negative as x && outside a (positions n) x

theorem some_mem {P : W → Prop} {i : W} {l : List W} :
    ((∃ j ∈ l, P j) ∨ P i) ↔ ∃ j ∈ i :: l, P j :=
  ⟨fun h => h.elim (fun v => v.elim fun j pair => ⟨j, .tail _ pair.1, pair.2⟩)
     (fun yes => ⟨i, .head _, yes⟩),
   fun h => h.elim fun j pair => by
     cases pair.1 with
     | head => exact .inr pair.2
     | tail _ mem => exact .inl ⟨j, mem, pair.2⟩⟩

theorem positive_iff (A : Batch (Fin n)) (x : Word n) :
    positive A x = true ↔ ∃ a ∈ A, Sub a x := by
  induction A with
  | nil => exact ⟨fun h => (nomatch h), fun h => h.elim fun _ p => nomatch p.1⟩
  | cons i l ih =>
    exact (or_bit _ _).symm.trans <| Iff.trans
      (Iff.intro (Or.imp ih.mp (above_iff _ _).mp) (Or.imp ih.mpr (above_iff _ _).mpr))
      some_mem

theorem negative_iff (A : Batch (Fin n)) (x : Word n) :
    negative A x = false ↔ ∃ a ∈ A, Sub x a := by
  induction A with
  | nil => exact ⟨fun h => (nomatch h), fun h => h.elim fun _ p => nomatch p.1⟩
  | cons i l ih =>
    exact (and_false _ _).trans <| Iff.trans
      (Iff.intro (Or.imp ih.mp (outside_iff _ _).mp) (Or.imp ih.mpr (outside_iff _ _).mpr))
      some_mem

theorem resize {P : Input W → Prop} (eq : m = n) (h : Test m P) : Test n P := eq ▸ h

def budget (n m : Nat) := (n+1)*m

theorem positive_test (A : Batch (Fin n)) :
    Test (budget n A.length) (fun x => positive A x = true) := by
  induction A with
  | nil => exact .lit false
  | cons i l ih =>
    have one : Test n (fun x => above i (positions n) x = true) :=
      resize (positions_length n) <| above_test i (positions n)
    exact (ih.either one).agree fun _ => or_bit _ _

theorem negative_test (A : Batch (Fin n)) :
    Test (budget n A.length) (fun x => negative A x = true) := by
  induction A with
  | nil => exact .lit true
  | cons i l ih =>
    have one : Test n (fun x => outside i (positions n) x = true) :=
      resize (positions_length n) <| outside_test i (positions n)
    exact (ih.both one).agree fun _ => and_bit _ _

end PNP.Pure.Cone

#print axioms PNP.Pure.Cone.positive_iff
#print axioms PNP.Pure.Cone.negative_iff
#print axioms PNP.Pure.Cone.positive_test
#print axioms PNP.Pure.Cone.negative_test
