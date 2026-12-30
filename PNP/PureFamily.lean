import PNP.PureSeparation

/-!
# From finite bounds to a polynomial-size exclusion criterion

Inputs are Boolean arrays indexed by Fin n. The same predicate family
must work for every polynomial bound and arbitrarily large lengths.
-/

namespace PNP.Pure

theorem mapped_length {U V : Type} (g : U → V) (l : List U) :
    (l.map g).length = l.length := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem mapped_mem {U V : Type} (g : U → V) {l : List U} {x : U} (h : x ∈ l) :
    g x ∈ l.map g := by
  induction h with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

theorem map_back {U V : Type} (g : U → V) (l : List U) {y : V} (h : y ∈ l.map g) :
    ∃ x, x ∈ l ∧ g x = y := by
  induction l with
  | nil => exact nomatch h
  | cons i l ih =>
    cases h with
    | head => exact ⟨i, .head _, rfl⟩
    | tail _ mem => exact (ih mem).elim fun x hx => ⟨x, .tail _ hx.1, hx.2⟩

theorem mapped_unique {U V : Type} (g : U → V)
    (inject : ∀ x y, g x = g y → x = y) {l : List U} (nd : l.Nodup) :
    (l.map g).Nodup := by
  induction nd with
  | nil => exact .nil
  | @cons i l diff _ ih =>
    exact .cons (fun j hj eq => (map_back g l hj).elim fun x hx =>
      diff x hx.1 (inject i x (eq.trans hx.2.symm))) ih

def positions : (n : Nat) → List (Fin n)
  | 0 => []
  | n+1 => ⟨0, Nat.zero_lt_succ n⟩ :: (positions n).map Fin.succ

theorem positions_length (n : Nat) : (positions n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ((mapped_length Fin.succ (positions n)).trans ih)

theorem positions_unique (n : Nat) : (positions n).Nodup := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    exact .cons (fun j hj eq =>
      (map_back Fin.succ (positions n) hj).elim fun x hx =>
        Nat.noConfusion (congrArg Fin.val (eq.trans hx.2.symm)))
      (mapped_unique Fin.succ (fun _ _ e => Fin.succ_inj.mp e) ih)

theorem positions_all (n : Nat) (i : Fin n) : i ∈ positions n := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ i.isLt)
  | succ n ih =>
    exact match i with
    | ⟨0, _⟩ => .head _
    | ⟨j+1, h⟩ => .tail _ (mapped_mem Fin.succ (ih ⟨j, Nat.lt_of_succ_lt_succ h⟩))

def index (n : Nat) : Index (Fin n) :=
  ⟨positions n, positions_unique n, positions_all n⟩

/-- Natural-coefficient polynomial expressions. -/
inductive Poly : (Nat → Nat) → Prop where
  | constant (c : Nat) : Poly (fun _ => c)
  | variableN : Poly (fun n => n)
  | add {p q : Nat → Nat} : Poly p → Poly q → Poly (fun n => p n + q n)
  | mul {p q : Nat → Nat} : Poly p → Poly q → Poly (fun n => p n * q n)

theorem Poly.power {p : Nat → Nat} (h : Poly p) (d : Nat) : Poly (fun n => p n ^ d) := by
  induction d with
  | zero => exact .constant 1
  | succ _ ih => exact .mul ih h

theorem reassociate (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => exact (add_eq ih (Eq.refl (a*b))).trans (Nat.mul_add a (b*c) b).symm

theorem powers (n d e : Nat) : n^d*n^e = n^(d+e) := by
  induction e with
  | zero => exact Nat.mul_one _
  | succ e ih =>
    exact (reassociate (n^d) (n^e) n).symm.trans (congrArg (fun x => x*n) ih)

theorem Poly.eventual {p : Nat → Nat} (h : Poly p) :
    ∃ d m : Nat, ∀ n, m ≤ n → p n ≤ n^d := by
  induction h with
  | constant c =>
    exact ⟨1, c, fun n cn => Nat.le_trans cn (Nat.le_of_eq (Nat.one_mul n).symm)⟩
  | variableN => exact ⟨1, 0, fun n _ => Nat.le_of_eq (Nat.one_mul n).symm⟩
  | @add p q _ _ hp hq =>
    exact hp.elim fun d ih => ih.elim fun a left =>
      hq.elim fun e jh => jh.elim fun b right =>
      ⟨d+e+1, a+b+2, fun n hn =>
        have ab := Nat.le_trans (Nat.le_add_right (a+b) 2) hn
        have two := Nat.le_trans (Nat.le_add_left 2 (a+b)) hn
        have pos : n > 0 := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) two
        have l := Nat.le_trans (left n (Nat.le_trans (Nat.le_add_right a b) ab))
          (Nat.pow_le_pow_right pos (Nat.le_add_right d e))
        have r := Nat.le_trans (right n (Nat.le_trans (Nat.le_add_left b a) ab))
          (Nat.pow_le_pow_right pos (Nat.le_add_left e d))
        Nat.le_trans (Nat.add_le_add l r)
          (Nat.le_trans (Nat.le_of_eq (Nat.mul_two _).symm) (Nat.mul_le_mul_left _ two))⟩
  | mul _ _ hp hq =>
    exact hp.elim fun d ih => ih.elim fun a left =>
      hq.elim fun e jh => jh.elim fun b right =>
      ⟨d+e, a+b, fun n hn =>
        Nat.le_trans (Nat.mul_le_mul
          (left n (Nat.le_trans (Nat.le_add_right a b) hn))
          (right n (Nat.le_trans (Nat.le_add_left b a) hn))) (Nat.le_of_eq (powers n d e))⟩

theorem Poly.count {p : Nat → Nat} (h : Poly p) :
    Poly (fun n => countCost n (p n)) :=
  .add (.mul (.mul (.constant 2) (.add .variableN (.constant 1))) .variableN)
    (.mul h .variableN)

theorem poly_cut : Poly cutCost := (Poly.constant 0).count

theorem Poly.layer {p : Nat → Nat} (h : Poly p) :
    Poly (fun n => layerCost n (p n)) :=
  .add (.mul (.constant 2) h) (.mul poly_cut .variableN)

theorem Poly.band {p : Nat → Nat} (h : Poly p) (d : Nat) :
    Poly (fun n => bandCost n (p n) d) := by
  induction d with
  | zero =>
    exact (poly_cut.add ((poly_cut.add h.layer).add (.constant 1))).add (.constant 1)
  | succ _ ih =>
    exact (ih.add ((ih.add ih.count).add (.constant 1))).add (.constant 1)

theorem Poly.probe {p : Nat → Nat} (h : Poly p) (d : Nat) :
    Poly (fun n => probeCost n (p n) d) :=
  poly_cut.add (h.band d)

theorem Within.relax {W : Type} {A B : Batch W} {s t e : Nat} (h : Within t A B e)
    (le : s ≤ t) : Within s A B e :=
  fun _ test => h _ (test.weaken le)

theorem Trace.relax {W : Type} {f : Input W → Prop} {A B : Batch W} {s t k loss : Nat}
    (h : Trace t f A B k loss) (le : s ≤ t) : Trace s f A B k loss := by
  induction h with
  | start => exact .start
  | move _ step ih => exact .move ih (step.relax le)
  | drop _ step yes no ih => exact .drop ih (step.relax le) yes no

abbrev Family := (n : Nat) → Input (Fin n) → Prop

/-- General nonuniform shared programs. A program may be chosen anew at
    each length. There is no restriction on inversions, depth or uniformity. -/
def Small (F : Family) :=
  ∃ S, Poly S ∧ ∀ n, ∃ p : Program (Fin n), p.size ≤ S n ∧ Solves p (F n)

def LongAt (F : Family) (d s n : Nat) :=
  ∃ (A B : Batch (Fin n)) (k loss : Nat),
    Trace s (F n) A B k loss ∧ loss < A.length ∧ n < k*(d+1)

/-- The span parameter is fixed before choosing the test exponent. -/
def Long (F : Family) :=
  ∃ d, ∀ exponent start : Nat, ∃ n, start ≤ n ∧ LongAt F d (n^exponent) n

theorem finite_exclusion {F : Family} {n d s t : Nat}
    (mono : Increasing (F n)) (h : LongAt F d t n)
    (budget : probeCost n s d ≤ t)
    (p : Program (Fin n)) (cost : p.size ≤ s) : ¬ Solves p (F n) :=
  fun sol => h.elim fun _ h₁ => h₁.elim fun _ h₂ => h₂.elim fun _ h₃ => h₃.elim fun _ cert =>
    have sizeEq : (index n).items.length = n := positions_length n
    have le : probeCost (index n).items.length s d ≤ t :=
      Nat.le_trans (Nat.le_of_eq (congrArg (fun r => probeCost r s d) sizeEq)) budget
    have bound := general_bound (index n) d p cost sol mono (cert.1.relax le) cert.2.1
    Nat.not_le_of_lt cert.2.2 (Nat.le_trans bound (Nat.le_of_eq sizeEq))

theorem hard_lengths {F : Family} (mono : ∀ n, Increasing (F n)) (h : Long F)
    {S : Nat → Nat} (poly : Poly S) (m : Nat) :
    ∃ n, m ≤ n ∧ ∀ p : Program (Fin n), p.size ≤ S n → ¬Solves p (F n) :=
  h.elim fun d all =>
    (poly.probe d).eventual.elim fun exponent h₁ => h₁.elim fun start fit =>
      (all exponent (m+start)).elim fun n claim =>
        ⟨n, Nat.le_trans (Nat.le_add_right _ _) claim.1,
          finite_exclusion (mono n) claim.2
            (fit n (Nat.le_trans (Nat.le_add_left _ _) claim.1))⟩

/-- Sufficient condition only. Exhibiting one monotone NP family with
    Long remains a separate and unresolved mathematical obligation. -/
theorem no_polynomial_family {F : Family} (mono : ∀ n, Increasing (F n)) (h : Long F) :
    ¬ Small F :=
  fun small => small.elim fun _ hs =>
    (hard_lengths mono h hs.1 0).elim fun n bad =>
      (hs.2 n).elim fun p good => bad.2 p good.1 good.2

end PNP.Pure

#print axioms PNP.Pure.Poly.probe
#print axioms PNP.Pure.finite_exclusion
#print axioms PNP.Pure.hard_lengths
#print axioms PNP.Pure.no_polynomial_family
