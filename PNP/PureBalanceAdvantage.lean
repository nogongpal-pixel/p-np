import PNP.PureBalanceTrade

/-!
# Inverse-polynomial advantage forces almost three quarters of n bits

The cost functions are natural-coefficient polynomials. Neither a
common verifier nor a common choice of the witness width is assumed.
This is a restriction on predicting the original Balance target.
-/

namespace PNP.Pure.Balance

open Tape Vote

variable {n d k t w u a h m v : Nat} {V : Family} {p : Program (Fin (n+m))}
  {g : Word n → Bool}

theorem find_groups (pos : 0 < u) (large : u+u ≤ k) :
    ∃ d, 0 < d ∧ k ≤ (u+u)*d ∧ u*d ≤ k ∧ d ≤ k := by
  have twice : 0 < u+u := Nat.lt_of_lt_of_le pos (Nat.le_add_right _ _)
  obtain ⟨d,ispos,under,over⟩ := round_blocks twice k
  have half : u*d ≤ k := by
    have le : u*d + u*d ≤ k+k :=
      Nat.le_trans (Nat.le_of_eq (product_sum _ _ _).symm)
        (Nat.le_trans over (Nat.add_le_add_left large _))
    exact Nat.le_of_not_lt fun bad => Nat.not_le_of_lt (Nat.add_lt_add bad bad) le
  exact ⟨d,ispos,under,half,Nat.le_trans (Nat.le_mul_of_pos_left _ pos) half⟩

theorem trade_scale (positive : 0 < u) (small : u*d ≤ k) (high : (k+k)*a < (k+d)*h) :
    (u+u)*a < (u+1)*h := by
  have eq : k*((u+u)*a) = u*((k+k)*a) :=
    (reassociate _ _ _).symm.trans <|
      (times ((Nat.mul_add _ _ _).trans ((product_sum _ _ _).symm.trans (Nat.mul_comm _ _))) rfl).trans
        (reassociate _ _ _)
  have le : u*(k+d) ≤ k*(u+1) :=
    Nat.le_trans (Nat.le_of_eq (Nat.mul_add _ _ _)) (Nat.add_le_add
      (Nat.le_of_eq (Nat.mul_comm _ _)) small)
  refine Nat.lt_of_not_ge fun bad => Nat.not_le_of_lt ?_ (Nat.mul_le_mul_left k bad)
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq eq) <|
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left high positive) <|
      Nat.le_trans (Nat.le_of_eq (reassociate _ _ _).symm) <|
        Nat.le_trans (Nat.mul_le_mul_right _ le) (Nat.le_of_eq (reassociate _ _ _))

def loss (u w : Nat) := (u+u)*(w+w)

theorem cubic_charge (pos : 0 < u) (kp : 0 < k) (width : k ≤ (u+u)*d) (bound : d ≤ k)
    (expense : loss u w ≤ k) (budgeted : t * loss u w ≤ k^3) :
    (t+d)*w ≤ d*(k*k) := by
  have kd : d * loss u w ≤ k^3 :=
    Nat.le_trans (Nat.mul_le_mul bound expense)
      (Nat.le_trans (Nat.le_mul_of_pos_right _ kp)
        (Nat.le_of_eq (cube_product _).symm))
  have both : (u+u)*((t+d)*w) ≤ k^3 := by
    have cap : ∀ x, t+d ≤ x+x → x * loss u w ≤ k^3 → (u+u)*((t+d)*w) ≤ k^3 := by
      intro x step ok
      have eq : (u+u)*((x+x)*w) = x * loss u w :=
        (times rfl ((product_sum _ _ _).trans (Nat.mul_add _ _ _).symm)).trans (swap_left _ _ _)
      exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ step))
        (Nat.le_trans (Nat.le_of_eq eq) ok)
    exact (Nat.le_total t d).elim (fun le => cap d (Nat.add_le_add_right le _) kd)
      (fun le => cap t (Nat.add_le_add_left le _) budgeted)
  have endcap : k^3 ≤ (u+u)*(d*(k*k)) :=
    Nat.le_trans (Nat.le_of_eq ((cube_product _).trans (reassociate _ _ _))) <|
      Nat.le_trans (Nat.mul_le_mul_right _ width) (Nat.le_of_eq (reassociate _ _ _))
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans both endcap)
    (Nat.lt_of_lt_of_le pos (Nat.le_add_right _ _))

def Beats (u : Nat) (g : Word n → Bool) :=
  (u+1)*(layer n).length ≤ (u+u)*scoreOn g

theorem costly_bias (sol : Solves p (V (n+m))) (cost : p.size ≤ v) (mark : Marks V m g)
    (good : Enough n (rate n+rate n) (turns n))
    (pos : 0 < u) (scale : u+u ≤ turns n) (expense : loss u (charge n v) ≤ turns n)
    (win : (SingleOn V (negative n) m ∧ Beats u g) ∨
      (SingleOn V (positive n) m ∧ Beats u (fun x => !g x))) :
    (turns n)^3 < 2^m * loss u (charge n v) := by
  obtain ⟨d,hp,width,small,bound⟩ := find_groups pos scale
  apply Nat.lt_of_not_ge
  intro cheap
  have cap := cubic_charge pos (Nat.zero_lt_succ _) width bound expense cheap
  have grp := grouped_charge sol cost mark good hp cap
  exact win.elim
    (fun z => Nat.not_le_of_lt (trade_scale pos small (grp.1 z.1)) z.2)
    (fun z => Nat.not_le_of_lt (trade_scale pos small (grp.2 z.1)) z.2)

theorem advantage_bits {P U : Nat → Nat} (poly : Poly P) (gap : Poly U) :
    ∃ e a : Nat, ∀ n, a ≤ n → 0 < U n → ∀ m, ∀ p : Program (Fin (n+m)),
      p.size ≤ P (n+m) → ∀ (V : Family) (g : Word n → Bool),
        Solves p (V (n+m)) → Marks V m g →
        ((SingleOn V (negative n) m ∧ Beats (U n) g) ∨
         (SingleOn V (positive n) m ∧ Beats (U n) (fun x => !g x))) →
        ∀ j : Nat, n ≤ 2^j → quarter n * 3 < m + j*e := by
  have chargePoly := charge_polynomial poly Poly.variableN
  have lossPoly : Poly (fun n => loss (U n) (charge n (P (n+n)))) :=
    (gap.add gap).mul (chargePoly.add chargePoly)
  obtain ⟨a,good⟩ := room_eventually
  obtain ⟨b,scale⟩ := grows_past (gap.add gap)
  obtain ⟨c,expense⟩ := grows_past lossPoly
  obtain ⟨e,d,bounded⟩ := lossPoly.eventual
  refine ⟨e,a+b+(c+d),?_⟩
  intro n ge pos m p size V g sol mark win j power
  rcases Nat.lt_or_ge n m with big | short
  · have le : quarter n * 3 ≤ n := Nat.le_trans
      (Nat.mul_le_mul_left _ (by decide : 3 ≤ 4)) (bracket n).1
    exact Nat.lt_of_le_of_lt le (Nat.lt_of_lt_of_le big (Nat.le_add_right _ _))
  · have ab := Nat.le_trans (Nat.le_add_right _ _) ge
    have cd := Nat.le_trans (Nat.le_add_left _ _) ge
    have gate := Nat.le_trans size (lengths_increase poly (Nat.add_le_add_left short n))
    exact bit_penalty (bounded n (Nat.le_trans (Nat.le_add_left _ _) cd)) power
      (costly_bias sol gate mark (good n (Nat.le_trans (Nat.le_add_right _ _) ab)) pos
        (scale n (Nat.le_trans (Nat.le_add_left _ _) ab))
        (expense n (Nat.le_trans (Nat.le_add_right _ _) cd)) win)

end PNP.Pure.Balance

#print axioms PNP.Pure.Balance.find_groups
#print axioms PNP.Pure.Balance.trade_scale
#print axioms PNP.Pure.Balance.cubic_charge
#print axioms PNP.Pure.Balance.costly_bias
#print axioms PNP.Pure.Balance.advantage_bits
