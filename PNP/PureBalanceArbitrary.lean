import PNP.PureBalanceSharp

/-!
# A lengthwise bound without a uniform witness-length hypothesis

Both the verifier circuit and the number of witness pins may be
chosen separately at each input length. Gate cost is measured in
the combined input size. Only the polynomial bound is fixed.
-/

namespace PNP.Pure.Balance

open Tape Vote

variable {n m v : Nat} {P : Nat → Nat}

def sliceSpec (n m : Nat) (p : Program (Fin (n+m))) :=
  ∀ x : Word n, family n x ↔ ∃ y : Word m, output p (append x y) = true

/-- Regard a single finite circuit as a predicate on just its own length. -/
def sliceFamily {k : Nat} (p : Program (Fin k)) : Family :=
  fun t x => ∃ h : t = k, output p (h ▸ x) = true

theorem slice_solves {k : Nat} (p : Program (Fin k)) : Solves p (sliceFamily p k) :=
  fun _ => ⟨fun h => h.elim fun _ hy => hy, fun h => ⟨rfl,h⟩⟩

theorem slice_covers {p : Program (Fin (n+m))} (spec : sliceSpec n m p) :
    Covers (sliceFamily p) n (words m) := by
  intro x mem
  obtain ⟨y,yes⟩ := (spec x).mp ((labels n (budget n) (turns n)).1 x mem)
  obtain ⟨z,hz,eq⟩ := representatives y
  have same := program_respects p (same_append (x := x) (x' := x) (fun _ => rfl) eq)
  exact ⟨z,hz,(slice_solves p _).mpr (same.trans yes)⟩

theorem slice_volume {p : Program (Fin (n+m))} (spec : sliceSpec n m p)
    (cost : p.size ≤ v) (room : charge n v + charge n v ≤ turns n) :
    (turns n)^3 < 2^m * charge n v := by
  have sound : ∀ (x : Word n) (y : Word m), sliceFamily p (n+m) (append x y) → family n x :=
    fun x y yes => (spec x).mpr ⟨y, (slice_solves p _).mp yes⟩
  exact Nat.lt_of_lt_of_eq
    (finite_cover sound cost (slice_solves p) room _ (slice_covers spec))
    (times (word_count _) rfl)

/-- A nonuniform verifier need not even use a common length function. -/
theorem arbitrary_lengths (bound : Poly P) :
    ∃ d a : Nat, ∀ n, a ≤ n → ∀ m, ∀ p : Program (Fin (n+m)),
      p.size ≤ P (n+m) → sliceSpec n m p →
        ∀ j : Nat, n ≤ 2^j → quarter n * 3 < m + j*d := by
  have cost := charge_polynomial bound (Poly.variableN)
  obtain ⟨a,room⟩ := grows_past (cost.add cost)
  obtain ⟨d,b,poly⟩ := cost.eventual
  refine ⟨d,a+b,?_⟩
  intro n ge m p size spec j scale
  rcases Nat.lt_or_ge n m with big | small
  · have le : quarter n * 3 ≤ n := Nat.le_trans
      (Nat.mul_le_mul_left _ (by decide : 3 ≤ 4)) (bracket n).1
    exact Nat.lt_of_le_of_lt le (Nat.lt_of_lt_of_le big (Nat.le_add_right _ _))
  · have gate := Nat.le_trans size (lengths_increase bound (Nat.add_le_add_left small n))
    exact bit_penalty (poly n (Nat.le_trans (Nat.le_add_left _ _) ge)) scale
      (slice_volume spec gate (room n (Nat.le_trans (Nat.le_add_right _ _) ge)))

theorem arbitrary_verifier {V : Family} (small : Small V) :
    ∃ d a : Nat, ∀ n, a ≤ n → ∀ m,
      (∀ x : Word n, family n x ↔ ∃ y : Word m, V (n+m) (append x y)) →
        ∀ j : Nat, n ≤ 2^j → quarter n * 3 < m + j*d := by
  obtain ⟨P,bound,all⟩ := small
  obtain ⟨d,a,wide⟩ := arbitrary_lengths bound
  refine ⟨d,a,?_⟩
  intro n ge m spec
  obtain ⟨p,size,sol⟩ := all (n+m)
  refine wide n ge m p size ?_
  intro x
  exact (spec x).trans ⟨fun yes => yes.elim fun y hy => ⟨y,(sol _).mp hy⟩,
    fun yes => yes.elim fun y hy => ⟨y,(sol _).mpr hy⟩⟩

end PNP.Pure.Balance

#print axioms PNP.Pure.Balance.slice_solves
#print axioms PNP.Pure.Balance.slice_covers
#print axioms PNP.Pure.Balance.slice_volume
#print axioms PNP.Pure.Balance.arbitrary_lengths
#print axioms PNP.Pure.Balance.arbitrary_verifier
