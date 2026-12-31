import PNP.PureCrossBound
import PNP.PureBalanceScale
import PNP.PureArityBlocks

/-!
# From the finite counting argument to an explicit quadratic bound

If the state list has at most 2^s entries, s positive, then on lengths
N(k) sufficiently large compared to s every correct machine needs time
at least N(k)^2 / (432s). The threshold is common to all these machines.
-/

namespace PNP.Pure.Tape.Bounds

open Triangle Window Balance Vote

variable {Q Γ : Type} {M : Machine Q Γ} {F : Family} {s k t L : Nat}

theorem quarter_small (k : Nat) :
    (quarter k + quarter k) * 2 ≤ k :=
  have eq : (quarter k + quarter k) * 2 = quarter k * 4 :=
    (congrArg (· * 2) (Nat.mul_two (quarter k)).symm).trans (reassociate _ 2 2)
  Nat.le_trans (Nat.le_of_eq eq) (bracket k).1

theorem available (pos : 0 < s) (small : s ≤ quarter k) :
    ∃ L, quarter k + s*L ≤ k ∧ k+1 ≤ s*L*2 := by
  let u := quarter k
  have low := quarter_small k
  have uk : u ≤ k := Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)) low)
  obtain ⟨rest,eq⟩ := difference uk
  obtain ⟨L,j,slot⟩ := Arity.quotient_exists pos rest
  have key : k = u+s*L+j.val :=
    eq.trans ((congrArg (u+·) slot).trans (Nat.add_assoc _ _ _).symm)
  have cost : u+s*L ≤ k := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq key.symm)
  have cut : u+j.val < u+u := Nat.add_lt_add_left (Nat.lt_of_lt_of_le j.isLt small) _
  have lt : k < (u+u)+s*L :=
    Nat.lt_of_le_of_lt (Nat.le_of_eq (key.trans (Nat.add_right_comm _ _ _))) (Nat.add_lt_add_right cut _)
  have below : (u+u)+(u+u) ≤ k := Nat.le_trans (Nat.le_of_eq (Nat.mul_two _).symm) low
  have left : u+u < s*L := Nat.lt_of_add_lt_add_left (Nat.lt_of_le_of_lt below lt)
  exact ⟨L,cost,Nat.lt_of_lt_of_le lt (Nat.le_trans
    (Nat.add_le_add_right (Nat.le_of_lt left) _) (Nat.le_of_eq (Nat.mul_two _).symm))⟩

theorem count_ready (small : J k ≤ 2^quarter k) (low : quarter k + s*L ≤ k) :
    J k * (2^s)^L ≤ 2^k :=
  Nat.le_trans (Nat.mul_le_mul_right _ small) <|
    Nat.le_trans (Nat.le_of_eq
      ((congrArg (2^quarter k * ·) (power_power 2 s L)).trans (powers _ _ _)))
      (Nat.pow_le_pow_right (Nat.zero_lt_succ _) low)

theorem eventually_ready : ∃ b, ∀ k, b ≤ k → J k ≤ 2^quarter k :=
  have poly : Poly J := (Poly.constant 54).mul (Poly.variableN.add (.constant 1))
  (grows_past poly).elim fun b all => ⟨b,fun k ge =>
    Nat.le_trans (all k ge) (Nat.le_of_eq (turns_eq k))⟩

theorem swap_mul (x y z : Nat) : x*(y*z) = y*(x*z) :=
  (reassociate x y z).symm.trans
    ((congrArg (· * z) (Nat.mul_comm x y)).trans (reassociate y x z))

theorem normalize (k : Nat) : N k * N k = 216*((k+1)*J k) := by
  have twice : N k = 2*J k := (N_eq k).trans (reassociate 2 54 (k+1))
  calc
    _ = (108*(k+1)) * (2*J k) := congr (congrArg Nat.mul (N_eq k)) twice
    _ = 108*((k+1)*(2*J k)) := reassociate _ _ _
    _ = 108*(2*((k+1)*J k)) := congrArg (108*·) (swap_mul _ _ _)
    _ = 216*((k+1)*J k) := (reassociate 108 2 _).symm

theorem to_quadratic (time : J k * L ≤ t) (scale : k+1 ≤ s*L*2) :
    N k * N k ≤ 432*s*t := by
  have le : (k+1)*J k ≤ 2*(s*t) :=
    Nat.le_trans (Nat.mul_le_mul_right _ scale) <| Nat.le_trans
      (Nat.le_of_eq (show s*L*2*J k = 2*(s*(J k * L)) by
        rw [Nat.mul_comm (s*L) 2, reassociate, reassociate s, Nat.mul_comm L (J k)]))
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ time))
  exact Nat.le_trans (Nat.le_of_eq (normalize k)) <|
    Nat.le_trans (Nat.mul_le_mul_left 216 le)
      (Nat.le_of_eq ((reassociate 216 2 (s*t)).symm.trans (reassociate 432 s t).symm))

theorem quadratic (pos : 0 < s) (small : s ≤ quarter k) (ok : J k ≤ 2^quarter k)
    (matrix : HasMatrix F) (correct : CorrectAt M F (N k) t) (size : M.states.length ≤ 2^s) :
    N k * N k ≤ 432*s*t :=
  (available pos small).elim fun _ fit =>
    have two : 2 ≤ 2^s := Nat.pow_le_pow_right (Nat.zero_lt_succ 1) (show 1 ≤ s from pos)
    to_quadratic (lower matrix correct size two (count_ready ok fit.1)) fit.2

theorem quadratic_all : ∃ b, ∀ k, b ≤ k → ∀ s, 0 < s → 4*s ≤ k →
    ∀ F, HasMatrix F → ∀ (Q Γ : Type) (M : Machine Q Γ) t,
    CorrectAt M F (N k) t → M.states.length ≤ 2^s → N k * N k ≤ 432*s*t := by
  obtain ⟨b,ready⟩ := eventually_ready
  refine ⟨b,fun k ge s pos fit F matrix Q Γ M t good size => ?_⟩
  have le : s ≤ quarter k := Nat.le_of_not_lt fun gt =>
    Nat.not_le_of_lt (bracket k).2 <| Nat.le_trans (Nat.mul_le_mul_right _ gt)
      (Nat.le_trans (Nat.le_of_eq (Nat.mul_comm s 4)) fit)
  exact quadratic pos le (ready k ge) matrix good size

end PNP.Pure.Tape.Bounds

#print axioms PNP.Pure.Tape.Bounds.quarter_small
#print axioms PNP.Pure.Tape.Bounds.available
#print axioms PNP.Pure.Tape.Bounds.count_ready
#print axioms PNP.Pure.Tape.Bounds.eventually_ready
#print axioms PNP.Pure.Tape.Bounds.swap_mul
#print axioms PNP.Pure.Tape.Bounds.normalize
#print axioms PNP.Pure.Tape.Bounds.to_quadratic
#print axioms PNP.Pure.Tape.Bounds.quadratic
#print axioms PNP.Pure.Tape.Bounds.quadratic_all
