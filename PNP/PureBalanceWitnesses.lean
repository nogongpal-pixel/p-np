import PNP.PureBalanceAgreement
import PNP.PureLiftProgram

/-!
# A lower bound on certificate covers

Fix any predicate with polynomial-size general programs. If accepting
some fixed certificate is sound for this family, then no collection
of at most K times a polynomial many certificates can cover even a
1/(2K) fraction of the chosen positive sample at large lengths.
-/

namespace PNP.Pure.Balance

open Tape

variable {n m : Nat} {V : Family} {q S : Nat → Nat}

theorem fixed_pins (n : Nat) (y : Word m) :
    Available (raw n) (fun x => append x y) := by
  intro i
  rcases Nat.lt_or_ge i.val n with left | right
  · exact (Run.pin (raw n) ⟨i.val,left⟩).agree fun x => (append_left x y ⟨i.val,left⟩).symm
  · obtain ⟨j,eq⟩ := difference right
    have lt := Nat.lt_of_add_lt_add_left (Nat.lt_of_le_of_lt (Nat.le_of_eq eq.symm) i.isLt)
    have pos : i = (⟨n+j, Nat.add_lt_add_left lt n⟩ : Fin (n+m)) := Fin.ext eq
    refine (Run.lit _ (y ⟨j,lt⟩)).agree ?_
    intro x
    rw [pos]
    exact (append_right _ _ _ _).symm

def accepts (V : Family) (T : Batch (Fin m)) (x : Word n) :=
  ∃ y ∈ T, V (n+m) (append x y)

theorem unite (p : Program (Fin (n+m))) (sol : Solves p (V (n+m))) (T : Batch (Fin m)) :
    ∃ r : Program (Fin n), r.size ≤ (p.size+1)*T.length ∧ Solves r (accepts V T) := by
  obtain ⟨r,cost,eq⟩ := Run.any (e := raw n) T (fun y x => output p (append x y))
    (fun y _ => Available.substitute p (fixed_pins n y))
  refine ⟨r,cost,fun x => ?_⟩
  have test := (bit_congr (eq x)).trans (any_iff _ _)
  exact Iff.trans (b := ∃ y ∈ T, output p (append x y) = true)
    ⟨fun h => h.elim fun y hy => ⟨y, hy.1, (sol _).mp hy.2⟩,
     fun h => h.elim fun y hy => ⟨y, hy.1, (sol _).mpr hy.2⟩⟩ test.symm

def Sound (V : Family) (q : Nat → Nat) :=
  ∀ n (x : Word n) (y : Word (q n)), V (n+q n) (append x y) → family n x

def Covers (V : Family) (n : Nat) (T : Batch (Fin m)) :=
  ∀ x ∈ positive n, accepts V T x

theorem unbalanced {g : Word n → Bool} (near : NearHalf g)
    (eq : (negative n).length = massAt n) (sound : ∀ x, g x = true → family n x) :
    rate n * hits (positive n) g < massAt n := by
  have no : hits (negative n) g = 0 :=
    Cone.empty _ fun x mem yes => (labels n (budget n) (turns n)).2 x mem (sound x yes)
  have part := Cone.partition (negative n) g
  rw [no, Nat.zero_add, eq] at part
  have small := near.1
  unfold correct at small
  rw [part, Nat.mul_add, Nat.succ_mul] at small
  exact Nat.lt_of_add_lt_add_right (Nat.lt_of_lt_of_eq small (Nat.add_comm _ _))

theorem tiny_fraction (small : Small V) (len : Poly q) (sound : Sound V q)
    (u : Poly S) :
    ∃ d, ∀ n, d ≤ n → (positive n).length = massAt n ∧
      ∀ T : Batch (Fin (q n)), T.length ≤ turns n*S n →
        ∃ r : Program (Fin n), Solves r (accepts V T) ∧
          rate n * hits (positive n) (output r) < massAt n := by
  obtain ⟨P, size, all⟩ := small
  have poly := ((size.compose (Poly.variableN.add len)).add (.constant 1)).mul u
  obtain ⟨a, ok⟩ := huge_sample poly
  obtain ⟨b, fit⟩ := feasible (Poly.constant 0)
  refine ⟨a+b, ?_⟩
  intro n ge
  obtain ⟨p, cost, solves⟩ := all (n+q n)
  have sides := counts (optimal (fit n (Nat.le_trans (Nat.le_add_left _ _) ge))).2
  refine ⟨sides.1, ?_⟩
  intro T short
  obtain ⟨r, le, sol⟩ := unite p solves T
  have cap : r.size ≤ turns n*((P (n+q n)+1)*S n) :=
    Nat.le_trans le <| Nat.le_trans (Nat.mul_le_mul (Nat.succ_le_succ cost) short)
      (Nat.le_of_eq (Vote.swap_left _ _ _))
  have near := ok n (Nat.le_trans (Nat.le_add_right _ _) ge) r cap
  exact ⟨r,sol,unbalanced near sides.2 fun x yes =>
    ((sol x).mpr yes).elim fun y h => sound n x y h.2⟩

theorem cover_lower (small : Small V) (len : Poly q) (sound : Sound V q)
    (u : Poly S) :
    ∃ d, ∀ n, d ≤ n → ∀ T : Batch (Fin (q n)),
      Covers V n T → turns n*S n < T.length := by
  obtain ⟨d, all⟩ := tiny_fraction small len sound u
  refine ⟨d, ?_⟩
  intro n ge T cover
  apply Nat.lt_of_not_ge
  intro short
  obtain ⟨size, cheap⟩ := all n ge
  obtain ⟨r, sol, low⟩ := cheap T short
  have full : hits (positive n) (output r) = massAt n :=
    (Cone.full _ fun x mem => (sol x).mp (cover x mem)).trans size
  rw [full] at low
  exact Nat.not_le_of_lt low (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _))

theorem full_cover (small : Small V) (n : Nat)
    (complete : ∀ x : Word n, family n x → ∃ y : Word (q n), V (n+q n) (append x y)) :
    Covers V n (words (q n)) := by
  obtain ⟨_, _, all⟩ := small
  obtain ⟨p, _, solves⟩ := all (n+q n)
  intro x hx
  obtain ⟨y, yes⟩ := complete x ((labels n (budget n) (turns n)).1 x hx)
  obtain ⟨z, mem, same⟩ := representatives y
  have eq := program_respects p (same_append (x := x) (x' := x) (fun _ => rfl) same)
  exact ⟨z, mem, (solves _).mpr (eq.trans ((solves _).mp yes))⟩

theorem witnesses (check : InP V) (len : Poly q)
    (spec : ∀ n (x : Word n), family n x ↔ ∃ y : Word (q n), V (n+q n) (append x y))
    (u : Poly S) :
    ∃ d, ∀ n, d ≤ n → turns n*S n < 2^q n := by
  have small := p_subset_small check
  have sound : Sound V q := fun n x y yes => (spec n x).mpr ⟨y,yes⟩
  obtain ⟨d, all⟩ := cover_lower small len sound u
  exact ⟨d, fun n ge => Nat.lt_of_lt_of_eq (all n ge _
    (full_cover (q := q) small n fun x => (spec n x).mp)) (word_count _)⟩

end PNP.Pure.Balance

#print axioms PNP.Pure.Balance.fixed_pins
#print axioms PNP.Pure.Balance.unite
#print axioms PNP.Pure.Balance.unbalanced
#print axioms PNP.Pure.Balance.tiny_fraction
#print axioms PNP.Pure.Balance.cover_lower
#print axioms PNP.Pure.Balance.full_cover
#print axioms PNP.Pure.Balance.witnesses
