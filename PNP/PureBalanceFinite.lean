import PNP.PureBalanceSamples
import PNP.PureCatalogueSize

/-!
# A quantitative criterion for constructing a hard finite slice

The sample budget accounts for two points per pair and n+1 layers.
A single chosen labeling defeats the entire catalogue at once.
-/

namespace PNP.Pure.Balance

open Tape Cycle

variable {n s k e : Nat} {A B : Batch (Fin n)}

def amount (n s k : Nat) := length (k+k) (Catalogue.ceiling n s)

def error (n s k : Nat) := (tolerance (k+k) (Catalogue.ceiling n s)).pred

def support (n s k : Nat) := amount n s k + amount n s k

def need (n s k : Nat) := support n s k * (n+1)

def Enough (n s k : Nat) := s ≤ 2^n ∧ support n s k ≤ (layer n).length

def pairs (n s k : Nat) :=
  orient (k+k) (Catalogue.tests n s) (amount n s k) (layer n)

def label (n s k : Nat) := upward (lhs (pairs n s k))

theorem fits_layer (h : Enough n s k) :
    amount n s k + amount n s k ≤ (layer n).length :=
  h.2

theorem complete (h : Close (Catalogue.tests n s) A B e) :
    Within s A B e := by
  intro g fit
  obtain ⟨u, mem, eq⟩ := Catalogue.complete fit
  exact Nat.le_trans (Nat.le_of_eq (Vote.hits_eq eq A).symm)
    (Nat.le_trans (h u mem) (Nat.le_of_eq (add_eq (Vote.hits_eq eq B) rfl)))

theorem clean (n s k : Nat) : Clean (layer n) (pairs n s k) :=
  chosen _ _ (unique_layer n) _

theorem included (n s k : Nat) : On (top n) (lhs (pairs n s k)) ∧
    On (top n) (rhs (pairs n s k)) :=
  ⟨fun x hx => at_top n x ((clean n s k).fromLeft x hx),
    fun x hx => at_top n x ((clean n s k).fromRight x hx)⟩

theorem labels (n s k : Nat) : Cone.Yes (label n s k) (lhs (pairs n s k)) ∧
    Cone.No (label n s k) (rhs (pairs n s k)) :=
  ⟨up_yes _, (clean n s k).up_no (at_top n)⟩

theorem counts (h : Enough n s k) :
    (lhs (pairs n s k)).length = amount n s k ∧ (rhs (pairs n s k)).length = amount n s k :=
  have len := (bound (k+k) (Catalogue.tests n s) (fits_layer h)).1
  ⟨(mapped_length _ _).trans len, (mapped_length _ _).trans len⟩

theorem compare (h : Enough n s k) (pos : 0 < k) :
    Within s (lhs (pairs n s k)) (rhs (pairs n s k)) (error n s k) ∧
    Within s (rhs (pairs n s k)) (lhs (pairs n s k)) (error n s k) :=
  have hp : 0 < k+k := Nat.lt_of_lt_of_le pos (Nat.le_add_right _ _)
  have both := within_catalogue hp (Catalogue.count_tests h.1) (fits_layer h)
  ⟨complete both.1, complete both.2⟩

theorem margin (n s : Nat) (h : 0 < k) : (k+k)*error n s k < amount n s k :=
  slack (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)) _

theorem finite (h : Enough n s k) (pos : 0 < k) :
    PairAt s k (label n s k) :=
  have len := counts h
  have on := included n s k
  have mark := labels n s k
  have cmp := compare h pos
  ⟨top n, lhs (pairs n s k), rhs (pairs n s k), error n s k, on.1, on.2,
    len.1.trans len.2.symm, mark.1, mark.2, cmp.1, cmp.2,
    Nat.lt_of_lt_of_eq (margin n s pos) len.1.symm⟩

end PNP.Pure.Balance

#print axioms PNP.Pure.Balance.complete
#print axioms PNP.Pure.Balance.clean
#print axioms PNP.Pure.Balance.included
#print axioms PNP.Pure.Balance.labels
#print axioms PNP.Pure.Balance.counts
#print axioms PNP.Pure.Balance.compare
#print axioms PNP.Pure.Balance.margin
#print axioms PNP.Pure.Balance.finite
