import PNP.PureHostileSize

/-!
# A second monotone family using the projected catalogue

Use the same layer, budget, sample size, and tolerance as Balance.
The orientations are chosen against a different list of Boolean tests.
No efficient way to compute these orientations is assumed.
-/

namespace PNP.Pure.Hostile

open Tape Cycle Balance

variable {n : Nat} {g : Word n → Bool}

def pool (n : Nat) := tests n (budget n) (budget n)

def selection (n : Nat) :=
  orient (rate n) (pool n) (massAt n) (layer n)

def yesSet (n : Nat) := lhs (selection n)

def noSet (n : Nat) := rhs (selection n)

def family : Family := fun n => upward (yesSet n)

def target (n : Nat) := Cone.positive (yesSet n)

def loss (n : Nat) := error n (budget n) (turns n)

theorem monotonicity (n : Nat) : Increasing (family n) := mono_up _

theorem boolean (n : Nat) : Labelled (family n) :=
  ⟨target n, fun _ => Iff.rfl⟩

theorem selected (n : Nat) : Clean (layer n) (selection n) :=
  chosen _ _ (unique_layer n) _

theorem marked (n : Nat) : Cone.Yes (family n) (yesSet n) ∧ Cone.No (family n) (noSet n) :=
  ⟨up_yes _, (selected n).up_no (at_top n)⟩

theorem sizes (h : Prepared n) :
    (yesSet n).length = massAt n ∧ (noSet n).length = massAt n :=
  have len := (bound (rate n) (pool n) (fits_layer (optimal h.2).2)).1
  ⟨(mapped_length _ _).trans len, (mapped_length _ _).trans len⟩

theorem closeness (h : Prepared n) :
    Close (pool n) (yesSet n) (noSet n) (loss n) ∧
    Close (pool n) (noSet n) (yesSet n) (loss n) :=
  have fit := (optimal h.2).2
  within_catalogue (p := rate n) (Nat.zero_lt_succ _)
    (catalogue_bound h.1 fit.1) (fits_layer fit)

theorem slack_bound (n : Nat) : rate n*loss n < massAt n :=
  margin _ _ (Nat.zero_lt_succ _)

theorem transport {A B : Batch (Fin n)} (close : Close (pool n) A B (loss n))
    {f : Word n → Prop} (listed : Listed n (budget n) (budget n) f)
    (label : ∀ x, f x ↔ g x = true) : hits A g ≤ hits B g + loss n :=
  listed.elim fun u hu =>
    have eq : ∀ x, u x = g x := fun x => bool_agree ((hu.2 x).symm.trans (label x))
    Nat.le_trans (Nat.le_of_eq (Vote.hits_eq eq A).symm)
      (Nat.le_trans (close u hu.1) (Nat.le_of_eq (add_eq (Vote.hits_eq eq B) rfl)))

theorem ordinary {A B : Batch (Fin n)} (close : Close (pool n) A B (loss n)) :
    Within (budget n) A B (loss n) :=
  fun _ fit => transport close (monotone fit) (fun _ => Iff.rfl)

theorem repeated_pair (h : Prepared n) : PairAt (budget n) (turns n) (family n) :=
  have both := closeness h
  have len := sizes h
  ⟨top n, yesSet n, noSet n, loss n,
   fun x mem => at_top n x ((selected n).fromLeft x mem),
   fun x mem => at_top n x ((selected n).fromRight x mem), len.1.trans len.2.symm,
   (marked n).1, (marked n).2, ordinary both.1, ordinary both.2,
   Nat.lt_of_lt_of_eq (slack_bound n) len.1.symm⟩

theorem abundant {S : Nat → Nat} (h : Poly S) :
    ∃ m, ∀ n, m ≤ n → PairAt (turns n*S n) (turns n) (family n) :=
  (accommodates h).elim fun m avail =>
    ⟨m, fun n ge => relax_pair (repeated_pair (avail n ge).1) (avail n ge).2⟩

theorem traces : Long family :=
  ⟨0, fun exponent start =>
    (abundant (Poly.variableN.power exponent)).elim fun a pairs =>
      (grows_past (Poly.variableN.add (.constant 1))).elim fun b grows =>
        let n := a+b+start
        have ha : a ≤ n := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
        have hb : b ≤ n := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
        have enough : n < turns n*(0+1) :=
          Nat.lt_of_lt_of_eq (grows n hb) (Nat.mul_one _).symm
        ⟨n, Nat.le_add_left _ _, long_at (relax_pair (pairs n ha)
          (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _))) enough⟩⟩

theorem cycles : Repeated family := (pairs_iff monotonicity boolean).mpr traces

theorem hard_lengths : Escapes family := (long_iff monotonicity boolean).mp traces

theorem not_small : ¬Small family := no_polynomial_family monotonicity traces

end PNP.Pure.Hostile

#print axioms PNP.Pure.Hostile.monotonicity
#print axioms PNP.Pure.Hostile.boolean
#print axioms PNP.Pure.Hostile.selected
#print axioms PNP.Pure.Hostile.marked
#print axioms PNP.Pure.Hostile.sizes
#print axioms PNP.Pure.Hostile.closeness
#print axioms PNP.Pure.Hostile.slack_bound
#print axioms PNP.Pure.Hostile.transport
#print axioms PNP.Pure.Hostile.ordinary
#print axioms PNP.Pure.Hostile.repeated_pair
#print axioms PNP.Pure.Hostile.abundant
#print axioms PNP.Pure.Hostile.traces
#print axioms PNP.Pure.Hostile.cycles
#print axioms PNP.Pure.Hostile.hard_lengths
#print axioms PNP.Pure.Hostile.not_small
