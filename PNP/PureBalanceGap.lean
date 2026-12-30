import PNP.PureProduct

/-!
# A finite discrepancy estimate with natural numbers

The two opposite orientations of a pair have mean multiplier p+1.
If p is positive and W = p*d with d = p*(2*b+1), a final weight
bounded by 2^b*(p+1)^W forces a one-sided gap strictly less than d.
-/

namespace PNP.Pure.Balance

open Vote

def tolerance (p b : Nat) := p*(b+b+1)

def length (p b : Nat) := p*tolerance p b

variable {a p b t s i j w d : Nat}

theorem decay (eq : t+s = a) : s*(a+1)^t ≤ a*a^t := by
  induction t generalizing s with
  | zero =>
    have h : s = a := (Nat.zero_add _).symm.trans eq
    exact Nat.le_of_eq (times h rfl)
  | succ t ih =>
    have next : t+(s+1) = a := (Nat.succ_add _ _).symm.trans eq
    have le : s ≤ a := Nat.le_trans (Nat.le_add_left s (t+1)) (Nat.le_of_eq eq)
    have step : s*(a+1) ≤ (s+1)*a :=
      Nat.le_trans (Nat.add_le_add_left le (s*a)) (Nat.le_of_eq (Nat.succ_mul _ _).symm)
    calc
      _ = (s*(a+1))*(a+1)^t :=
        (times rfl (Nat.mul_comm _ _)).trans (reassociate _ _ _).symm
      _ ≤ ((s+1)*a)*(a+1)^t := Nat.mul_le_mul_right _ step
      _ = ((s+1)*(a+1)^t)*a :=
        (reassociate _ _ _).trans <| (times rfl (Nat.mul_comm _ _)).trans (reassociate _ _ _).symm
      _ ≤ (a*a^t)*a := Nat.mul_le_mul_right _ (ih next)
      _ = _ := reassociate _ _ _

theorem basic (hp : 0 < p) :
    (p+1)*(factor p+1)^p ≤ (p+2)*(factor p)^p := by
  have eq : p+p*(p+1) = factor p := Nat.add_comm _ _
  apply Nat.le_of_mul_le_mul_left _ hp
  exact Nat.le_trans (Nat.le_of_eq (reassociate _ _ _).symm) <|
    Nat.le_trans (decay eq) (Nat.le_of_eq (reassociate _ _ _))

theorem advantage (hp : 0 < p) (d : Nat) :
    (p+1)^d*(factor p+1)^(p*d) ≤ (p+2)^d*(factor p)^(p*d) :=
  Nat.le_trans (Nat.le_of_eq
    ((times rfl (power_power _ _ _).symm).trans (prod_power _ _ _).symm)) <|
  Nat.le_trans (Nat.pow_le_pow_left (basic hp) _) <|
    Nat.le_of_eq ((prod_power _ _ _).trans (times rfl (power_power _ _ _)))

theorem square_bound (h : w ≤ 2^b*(p+1)^t) :
    w*w ≤ 2^(b+b)*(factor p+1)^t :=
  have eq : (p+1)^t*(p+1)^t = (factor p+1)^t :=
    (prod_power _ _ _).symm.trans (congrArg (·^t) (square p))
  Nat.le_trans (Nat.mul_le_mul h h) (Nat.le_of_eq
    ((rectangle _ _ _ _).trans (times (powers _ _ _) eq)))

theorem strictly (hp : 0 < p) (h : w ≤ 2^b*(p+1)^(length p b)) :
    (w*w)*p^(tolerance p b) < (factor p)^(length p b)*(p+2)^(tolerance p b) := by
  let d := tolerance p b
  let R := (factor p+1)^(length p b)
  have start : 2^(b+b) < 2^(b+b+1) :=
    Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_right (Nat.pow_pos (Nat.zero_lt_succ 1)))
      (Nat.mul_two _).symm
  have mid : 2^(b+b)*p^d < (p+1)^d :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right start (Nat.pow_pos hp)) (blocks hp _)
  calc
    _ ≤ (2^(b+b)*R)*p^d := Nat.mul_le_mul_right _ (square_bound h)
    _ = (2^(b+b)*p^d)*R :=
      (reassociate _ _ _).trans <| (times rfl (Nat.mul_comm _ _)).trans (reassociate _ _ _).symm
    _ < (p+1)^d*R := Nat.mul_lt_mul_of_pos_right mid (Nat.pow_pos (Nat.zero_lt_succ _))
    _ ≤ (p+2)^d*(factor p)^(p*d) := advantage hp d
    _ = _ := Nat.mul_comm _ _

theorem biased (hp : 0 < p) (h : Balanced p t w i j) (gap : i+d ≤ j) :
    (factor p)^t * (p+2)^d ≤ (w*w)*p^d := by
  obtain ⟨r, hr⟩ := difference gap
  let l := i+r
  have eq : j = l+d := hr.trans (Nat.add_right_comm _ _ _)
  have left : bias p i j = (p+2)^d * bias p i l := by
    unfold bias
    rw [eq, ← powers]
    exact (reassociate _ _ _).symm.trans (Nat.mul_comm _ _)
  have right : bias p j i = p^d * bias p l i := by
    unfold bias
    rw [eq, ← powers]
    exact (times (Nat.mul_comm _ _) rfl).trans (reassociate _ _ _)
  apply Nat.le_of_mul_le_mul_right _ (bias_pos hp i l)
  calc
    _ = (factor p)^t * bias p i j :=
      (reassociate _ _ _).trans (times rfl left.symm)
    _ ≤ (w*w)*bias p j i := h
    _ = ((w*w)*p^d)*bias p l i :=
      (times rfl right).trans (reassociate _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (bias_order p (Nat.le_add_right i r))

theorem discrepancy (hp : 0 < p) (h : Balanced p (length p b) w i j)
    (bound : w ≤ 2^b*(p+1)^(length p b)) : j < i + tolerance p b :=
  Nat.lt_of_not_ge fun gap => Nat.not_le_of_lt (strictly hp bound) (biased hp h gap)

theorem tolerance_pos (hp : 0 < p) (b : Nat) : 0 < tolerance p b :=
  Nat.mul_pos hp (Nat.zero_lt_succ _)

theorem slack (hp : 0 < p) (b : Nat) : p*(tolerance p b).pred < length p b :=
  Nat.mul_lt_mul_of_pos_left (Nat.pred_lt_self (tolerance_pos hp b)) hp

end PNP.Pure.Balance

#print axioms PNP.Pure.Balance.decay
#print axioms PNP.Pure.Balance.basic
#print axioms PNP.Pure.Balance.strictly
#print axioms PNP.Pure.Balance.biased
#print axioms PNP.Pure.Balance.discrepancy
#print axioms PNP.Pure.Balance.slack
