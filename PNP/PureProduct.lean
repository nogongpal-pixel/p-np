import PNP.PureFamily

/-!
# Natural-number estimates for a finite comparison game

The shrink and growth estimates use powers of integers only.
-/

namespace PNP.Pure.Vote

theorem swap_left (a b c : Nat) : a*(b*c) = b*(a*c) :=
  (reassociate _ _ _).symm.trans <|
    (congrArg (fun x => x*c) (Nat.mul_comm a b)).trans (reassociate _ _ _)

theorem rectangle (a b c d : Nat) : (a*b)*(c*d) = (a*c)*(b*d) := by
  conv => lhs; simp only [reassociate, Nat.mul_comm, swap_left]
  conv => rhs; simp only [reassociate, Nat.mul_comm, swap_left]

theorem times {a b c d : Nat} (h : a = b) (k : c = d) : a*c = b*d :=
  congr (congrArg Nat.mul h) k

theorem prod_power (a b t : Nat) : (a*b)^t = a^t*b^t := by
  induction t with
  | zero => rfl
  | succ t ih => exact (times ih rfl).trans (rectangle _ _ _ _)

theorem power_power (x a t : Nat) : (x^a)^t = x^(a*t) := by
  induction t with
  | zero => rfl
  | succ t ih => exact (times ih rfl).trans (powers _ _ _)

theorem growth (a t : Nat) : (a+t)*a^t ≤ a*(a+1)^t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    calc
      _ = ((a+t+1)*a)*a^t :=
        (times rfl (Nat.mul_comm (a^t) a)).trans (reassociate _ _ _).symm
      _ ≤ ((a+t)*(a+1))*a^t :=
        Nat.mul_le_mul_right _ <| Nat.le_trans (Nat.le_of_eq (Nat.succ_mul _ _))
          (Nat.add_le_add_left (Nat.le_add_right a t) _)
      _ = ((a+t)*a^t)*(a+1) :=
        (reassociate _ _ _).trans <|
          (times rfl (Nat.mul_comm _ _)).trans (reassociate _ _ _).symm
      _ ≤ (a*(a+1)^t)*(a+1) := Nat.mul_le_mul_right _ ih
      _ = _ := reassociate _ _ _

theorem double {a : Nat} (h : 0 < a) : 2*a^a ≤ (a+1)^a :=
  Nat.le_of_mul_le_mul_left
    (Nat.le_trans (Nat.le_of_eq ((reassociate a 2 (a^a)).symm.trans
      (times (Nat.mul_two a) rfl))) (growth a a)) h

theorem blocks {a : Nat} (h : 0 < a) (k : Nat) :
    2^k * a^(a*k) ≤ (a+1)^(a*k) :=
  Nat.le_trans (Nat.le_of_eq
    ((times rfl (power_power a a k).symm).trans (prod_power _ _ _).symm))
    (Nat.le_trans (Nat.pow_le_pow_left (double h) k)
      (Nat.le_of_eq (power_power _ _ _)))

def factor (p : Nat) := p*(p+2)

theorem square (p : Nat) : (p+1)*(p+1) = factor p + 1 :=
  (Nat.succ_mul p (p+1)).trans (Nat.add_assoc (p*(p+1)) p 1).symm

def half (p n : Nat) := factor p * (n+n+1)

def rounds (p n : Nat) := half p n + half p n

theorem pair_power (a t : Nat) : a^(t+t) = (a*a)^t :=
  (powers _ _ _).symm.trans (prod_power _ _ _).symm

theorem gap {p : Nat} (hp : 0 < p) (n : Nat) :
    2^(n+n) * (factor p)^(half p n) < (p+1)^(rounds p n) :=
  have pos : 0 < factor p := Nat.mul_pos hp (Nat.zero_lt_succ _)
  have start : 2^(n+n) < 2^(n+n+1) :=
    Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_right (Nat.pow_pos (Nat.zero_lt_succ 1)))
      (Nat.mul_two _).symm
  have endEq : (p+1)^(rounds p n) = (factor p + 1)^(half p n) :=
    (pair_power _ _).trans (congrArg (fun r => r^(half p n)) (square p))
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right start (Nat.pow_pos pos))
    (Nat.le_trans (blocks pos (n+n+1)) (Nat.le_of_eq endEq.symm))

theorem squeeze {p n seed mass : Nat} (hp : 0 < p) (init : seed ≤ 2^(n+n))
    (shrink : (p+1)^(rounds p n) * mass ≤ (factor p)^(rounds p n) * seed) :
    mass < (factor p)^(half p n) :=
  have pos : 0 < factor p := Nat.mul_pos hp (Nat.zero_lt_succ _)
  have eq : (factor p)^(rounds p n) * seed =
      (seed * (factor p)^(half p n)) * (factor p)^(half p n) :=
    (Nat.mul_comm _ _).trans <| (times rfl (powers _ _ _).symm).trans
      (reassociate _ _ _).symm
  have lt := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ init) (gap hp n)
  Nat.lt_of_not_ge fun high =>
    Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right lt (Nat.pow_pos pos))
      (Nat.le_trans (Nat.mul_le_mul_left _ high)
        (Nat.le_trans shrink (Nat.le_of_eq eq)))

def bias (p i j : Nat) := p^i * (p+2)^j

theorem bias_pos {p : Nat} (hp : 0 < p) (i j : Nat) : 0 < bias p i j :=
  Nat.mul_pos (Nat.pow_pos hp) (Nat.pow_pos (Nat.zero_lt_succ _))

theorem bias_add (p i j k l : Nat) : bias p (i+k) (j+l) = bias p i j * bias p k l :=
  (times (powers _ _ _).symm (powers _ _ _).symm).trans (rectangle _ _ _ _)

theorem bias_order (p : Nat) {i j : Nat} (h : i ≤ j) : bias p j i ≤ bias p i j := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    have eq : bias p (j+1) i = bias p j i * p :=
      (reassociate _ _ _).trans <|
        (times rfl (Nat.mul_comm _ _)).trans (reassociate _ _ _).symm
    exact Nat.le_trans (Nat.le_of_eq eq) <| Nat.le_trans
      (Nat.mul_le_mul ih (Nat.le_add_right p 2)) (Nat.le_of_eq (reassociate _ _ _))

def scale (p : Nat) : Bool → Bool → Nat
  | true, false => p
  | false, true => p+2
  | true, true => p+1
  | false, false => p+1

theorem high_bias (p : Nat) : bias p 1 0 = p :=
  (Nat.mul_one (p^1)).trans (Nat.one_mul p)

theorem low_bias (p : Nat) : bias p 0 1 = p+2 :=
  (Nat.one_mul ((p+2)^1)).trans (Nat.one_mul _)

theorem one_round (p : Nat) (u v : Bool) :
    factor p * bias p (bit u) (bit v) ≤
      (scale p u v * scale p u v) * bias p (bit v) (bit u) := by
  have tie : factor p ≤ (p+1)*(p+1) :=
    Nat.le_trans (Nat.le_succ _) (Nat.le_of_eq (square p).symm)
  cases u <;> cases v
  · exact Nat.mul_le_mul_right _ tie
  · exact Nat.le_of_eq <|
      (times rfl (low_bias p)).trans <| (reassociate _ _ _).trans <|
        (Nat.mul_comm _ _).trans (times rfl (high_bias p).symm)
  · exact Nat.le_of_eq <|
      (times rfl (high_bias p)).trans <| (reassociate _ _ _).trans <|
       (times rfl (Nat.mul_comm _ _)).trans <|
       (reassociate _ _ _).symm.trans (times rfl (low_bias p).symm)
  · exact Nat.mul_le_mul_right _ tie

def Balanced (p t w i j : Nat) :=
  (factor p)^t * bias p i j ≤ (w*w)*bias p j i

theorem update {p t w i j : Nat} (h : Balanced p t w i j) (u v : Bool) :
    Balanced p (t+1) (w*scale p u v) (i+bit u) (j+bit v) :=
  have left : (factor p)^(t+1)*bias p (i+bit u) (j+bit v) =
      ((factor p)^t*bias p i j) * (factor p*bias p (bit u) (bit v)) :=
    (times rfl (bias_add _ _ _ _ _)).trans (rectangle _ _ _ _)
  have right : ((w*scale p u v)*(w*scale p u v))*bias p (j+bit v) (i+bit u) =
      (w*w*bias p j i)*((scale p u v * scale p u v) * bias p (bit v) (bit u)) :=
    (times (rectangle _ _ _ _) (bias_add _ _ _ _ _)).trans (rectangle _ _ _ _)
  Nat.le_trans (Nat.le_of_eq left) <|
    Nat.le_trans (Nat.mul_le_mul h (one_round p u v)) (Nat.le_of_eq right.symm)

theorem margin {p n w i j : Nat} (hp : 0 < p) (h : Balanced p (rounds p n) w i j)
    (small : w < (factor p)^(half p n)) : j < i :=
  Nat.lt_of_not_ge fun bad =>
    have bound := Nat.le_of_mul_le_mul_right
      (Nat.le_trans h (Nat.mul_le_mul_left _ (bias_order p bad))) (bias_pos hp i j)
    have lt : w*w < (factor p)^(rounds p n) :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left w (Nat.le_of_lt small)) <|
        Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right small
          (Nat.pow_pos (Nat.mul_pos hp (Nat.zero_lt_succ _)))) (powers _ _ _)
    Nat.not_le_of_lt lt bound

end PNP.Pure.Vote

#print axioms PNP.Pure.Vote.growth
#print axioms PNP.Pure.Vote.gap
#print axioms PNP.Pure.Vote.squeeze
#print axioms PNP.Pure.Vote.update
#print axioms PNP.Pure.Vote.margin
