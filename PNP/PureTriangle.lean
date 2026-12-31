import PNP.PureTriangleLex
import PNP.PureTrianglePins

/-!
# A fixed increasing NP family with triangular comparison matrices

For every NP language G the same increasing family F both contains a
triple encoding of G and realizes strict and weak lexicographic comparison.
The comparison words are available independently of the witness width of G.
The construction alone supplies no superpolynomial uniform lower bound.
-/

namespace PNP.Pure.Tape.Triangle

variable {Q Γ : Type} {k : Nat} {T : Nat → Nat} {V G : Family} (M : Machine Q Γ)

theorem H_iff (poly : Poly T) (decides : M.Decides T V)
    (β : Bool) (x y : Word k) :
    H M T (N k) (U β x y) ↔ LexGT x y ∨ (Same x y ∧ β = true) :=
  (reduce_to_tags M poly decides β x y).elim fun e h => h.trans (tags_iff β e x y)

theorem diagonal (poly : Poly T) (decides : M.Decides T V) (β : Bool) (x : Word k) :
    H M T (N k) (U β x x) ↔ β = true :=
  (reduce_to_tags M poly decides β x x).elim fun e h =>
    h.trans (bit_congr (tie β e (fun _ => rfl)))

theorem off_diagonal (poly : Poly T) (decides : M.Decides T V)
    (β : Bool) (x y : Word k)
    (xy : H M T (N k) (U β x y) ↔ β = true)
    (yx : H M T (N k) (U β y x) ↔ β = true) : Same x y := by
  obtain ⟨e,eq⟩ := reduce_to_tags M poly decides β x y
  obtain ⟨f,rev⟩ := reduce_to_tags M poly decides β y x
  exact tags_identify β e f x y (eq.symm.trans xy) (rev.symm.trans yx)

theorem ordered_pair (poly : Poly T) (decides : M.Decides T V)
    (β : Bool) {x y : Word k} (gt : LexGT x y) :
    H M T (N k) (U β x y) ∧ ¬H M T (N k) (U β y x) := by
  obtain ⟨e,eq⟩ := reduce_to_tags M poly decides β x y
  obtain ⟨f,rev⟩ := reduce_to_tags M poly decides β y x
  have pair := gt.entries β e f
  exact ⟨eq.mpr pair.1,fun yes => Bool.false_ne_true (pair.2.symm.trans (rev.mp yes))⟩

def HasMatrix (F : Family) :=
  ∀ k (β : Bool),
    (∀ x y : Word k, F (N k) (U β x y) ↔ LexGT x y ∨ (Same x y ∧ β = true)) ∧
    (∀ x : Word k, F (N k) (U β x x) ↔ β = true) ∧
    (∀ x y : Word k, (F (N k) (U β x y) ↔ β = true) →
      (F (N k) (U β y x) ↔ β = true) → Same x y)

theorem matrix (poly : Poly T) (decides : M.Decides T V) : HasMatrix (H M T) :=
  fun _ β => ⟨H_iff M poly decides β,diagonal M poly decides β,off_diagonal M poly decides β⟩

def Embeds (G F : Family) (p : Nat → Nat) :=
  ∀ n (x : Word n), G n x ↔ F (encodedLength n (p n)) (triple x (p n))

theorem fixed_target (h : InNP G) :
    ∃ (F : Family) (p : Nat → Nat), InNP F ∧ (∀ n, Increasing (F n)) ∧
      HasMatrix F ∧ Poly p ∧ Poly (fun n => encodedLength n (p n)) ∧
      Embeds G F p ∧ (Small F → Small G) := by
  obtain ⟨V,p,verifier,len,spec⟩ := h
  obtain ⟨Q,Γ,A,time,poly,decides⟩ := verifier
  exact ⟨H A time,p,H_np A poly decides,H_increasing A poly decides,
    matrix A poly decides,len,encoded_poly len,triple_iff A poly decides spec,
    small_preimage A poly decides len spec⟩

end PNP.Pure.Tape.Triangle

#print axioms PNP.Pure.Tape.Triangle.H_iff
#print axioms PNP.Pure.Tape.Triangle.diagonal
#print axioms PNP.Pure.Tape.Triangle.off_diagonal
#print axioms PNP.Pure.Tape.Triangle.ordered_pair
#print axioms PNP.Pure.Tape.Triangle.matrix
#print axioms PNP.Pure.Tape.Triangle.fixed_target
