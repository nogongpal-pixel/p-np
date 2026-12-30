import PNP.PureHostileUnbounded

/-!
# An explicit near-square budget bound for both constructions

Put K = 2^floor(n/4). The numerical overhead here equals
8 (n+1) (6n+19). The defining maximality of the shared budget
implies K*K < (budget n + 1) * overhead n at every length.
No division or limit operation is used.
-/

namespace PNP.Pure.Hostile

open Tape Vote Balance

variable {n k s t q : Nat}

def overhead (n : Nat) := need n 1 1

theorem poly_overhead : Poly overhead :=
  poly_need (.constant 1) (.constant 1)

theorem quadratic (n s k : Nat) : amount n s k = k*k * amount n s 1 :=
  let b := Catalogue.ceiling n s
  let z := b+b+1
  have eq : k+k = k*2 := (Nat.mul_two _).symm
  (reassociate (k+k) (k+k) z).symm.trans <|
    (times ((times eq eq).trans (rectangle _ _ _ _)) rfl).trans <|
      (reassociate _ _ _).trans (times rfl (reassociate 2 2 z))

theorem linear (n : Nat) (pos : 0 < s) : amount n s 1 ≤ s*amount n 1 1 :=
  let a := Catalogue.ceiling n s
  let b := Catalogue.ceiling n 1
  have h : a ≤ s*b := ceiling_scales n pos (Nat.le_of_eq (Nat.mul_one _).symm)
  have bound : a+a+1 ≤ s*(b+b+1) :=
    Nat.le_trans (Nat.add_le_add (Nat.add_le_add h h) (Nat.le_mul_of_pos_left 1 pos))
      (Nat.le_of_eq ((add_eq (Nat.mul_add _ _ _).symm rfl).trans (Nat.mul_add _ _ _).symm))
  Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 2 bound))
    (Nat.le_of_eq ((times rfl (swap_left 2 s _)).trans (swap_left 2 s _)))

theorem need_bound (n k : Nat) (pos : 0 < s) :
    need n s k ≤ k*k * (s * overhead n) :=
  have m : amount n s k ≤ k*k*s*amount n 1 1 :=
    Nat.le_trans (Nat.le_of_eq (quadratic n s k)) <|
      Nat.le_trans (Nat.mul_le_mul_left _ (linear n pos)) (Nat.le_of_eq (reassociate _ _ _).symm)
  have both : Balance.support n s k ≤ k*k*s*Balance.support n 1 1 :=
    Nat.le_trans (Nat.add_le_add m m) (Nat.le_of_eq (Nat.mul_add _ _ _).symm)
  Nat.le_trans (Nat.mul_le_mul_right _ both)
    (Nat.le_of_eq ((reassociate _ _ _).trans (reassociate _ _ _)))

theorem raw_budget (n : Nat) :
    2^n < turns n * turns n * ((budget n+1)*overhead n) :=
  have stop : (layer n).length * (n+1) < need n (budget n+1) (turns n) :=
    Nat.mul_lt_mul_of_pos_right (maximal n) (Nat.zero_lt_succ _)
  Nat.lt_of_le_of_lt (populated n)
    (Nat.lt_of_lt_of_le stop (need_bound _ _ (Nat.zero_lt_succ _)))

theorem square_budget (n : Nat) :
    turns n * turns n < (budget n+1)*overhead n :=
  let k := turns n
  have eq : k^4 = k*k*(k*k) :=
    (times (times (times (Nat.one_mul _) rfl) rfl) rfl).trans (reassociate _ _ _)
  have strict : k*k*(k*k) < k*k*((budget n+1)*overhead n) :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_of_eq eq.symm) (fourth n)) (raw_budget n)
  Nat.lt_of_not_ge fun bad => Nat.not_le_of_lt strict (Nat.mul_le_mul_left _ bad)

theorem unit_ceiling (n : Nat) : Catalogue.ceiling n 1 = 3*n+9 :=
  let d := n+2
  have thrice : d+(d+d) = 3*d :=
    (Nat.add_assoc _ _ _).symm.trans <|
      (add_eq (Nat.mul_two _).symm rfl).trans (Nat.mul_comm d 3)
  have step : d+(d+d+2)*1 = 3*d+2 :=
    (add_eq rfl (Nat.mul_one _)).trans <| (Nat.add_assoc d (d+d) 2).symm.trans
      (add_eq thrice rfl)
  have eq : 3*d+2 = 3*n+3*2+2 := add_eq (Nat.mul_add 3 n 2) rfl
  congrArg (·+1) (step.trans eq)

theorem overhead_eq (n : Nat) : overhead n = 8*(6*n+19)*(n+1) :=
  let b := Catalogue.ceiling n 1
  let z := b+b+1
  have six : 3*n+3*n = 6*n :=
    (add_eq (Nat.mul_comm _ _) (Nat.mul_comm _ _)).trans <|
      (Nat.mul_add n 3 3).symm.trans (Nat.mul_comm _ _)
  have eq : z = 6*n+19 :=
    congrArg (·+1) <| (add_eq (unit_ceiling n) (unit_ceiling n)).trans <|
      (sum_grid _ _ _ _).trans (add_eq six rfl)
  have four : amount n 1 1 = 4 * (6*n+19) :=
    (reassociate 2 2 z).symm.trans (times rfl eq)
  have eight : Balance.support n 1 1 = 8*(6*n+19) :=
    (Nat.two_mul _).symm.trans <| (times rfl four).trans (reassociate _ _ _).symm
  times eight rfl

theorem available_size (small : s*overhead n ≤ turns n*turns n) : s ≤ budget n :=
  Nat.le_of_not_lt fun lt => Nat.not_le_of_lt (square_budget n)
    (Nat.le_trans (Nat.mul_le_mul_right _ lt) small)

theorem weaken_enough (h : Enough n s k) (low : t ≤ s) : Enough n t k :=
  have a : Catalogue.ceiling n t ≤ Catalogue.ceiling n s :=
    Nat.succ_le_succ (Nat.add_le_add_left (Nat.mul_le_mul_left _ low) _)
  have one : amount n t k ≤ amount n s k :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.add_le_add a a)))
  ⟨Nat.le_trans low h.1, Nat.le_trans (Nat.add_le_add one one) h.2⟩

theorem original_square (h : Prepared n) (p : Program (Fin n))
    (small : layerCost n p.size * overhead n ≤ turns n * turns n) :
    Narrow (Balance.target n) (output p) :=
  have room := weaken_enough (optimal h.2).2 (available_size small)
  two_sided (extend_both h.2 (hard_sample room p (Nat.le_refl _)))

theorem projected_square (h : Prepared n) (p : Program (Fin (n+q)))
    (small : 2*p.size*overhead n ≤ turns n*turns n)
    {g : Word n → Bool}
    (label : ∀ x ∈ layer n, (∃ y : Word q, output p (append x y) = true) ↔ g x = true) :
    Narrow (target n) g :=
  local_accuracy h p (available_size small) label

theorem size_lower (h : Prepared n) (p : Program (Fin (n+q)))
    (solves : ∀ x ∈ layer n, family n x ↔ ∃ y : Word q, output p (append x y) = true) :
    turns n*turns n < 2*p.size*(8*(6*n+19)*(n+1)) :=
  Nat.lt_of_lt_of_le (square_budget n) <| Nat.le_trans
    (Nat.mul_le_mul_right _ (exact_lower h p solves))
    (Nat.le_of_eq (times rfl (overhead_eq n)))

end PNP.Pure.Hostile

#print axioms PNP.Pure.Hostile.poly_overhead
#print axioms PNP.Pure.Hostile.quadratic
#print axioms PNP.Pure.Hostile.linear
#print axioms PNP.Pure.Hostile.need_bound
#print axioms PNP.Pure.Hostile.raw_budget
#print axioms PNP.Pure.Hostile.square_budget
#print axioms PNP.Pure.Hostile.unit_ceiling
#print axioms PNP.Pure.Hostile.overhead_eq
#print axioms PNP.Pure.Hostile.available_size
#print axioms PNP.Pure.Hostile.weaken_enough
#print axioms PNP.Pure.Hostile.original_square
#print axioms PNP.Pure.Hostile.projected_square
#print axioms PNP.Pure.Hostile.size_lower
