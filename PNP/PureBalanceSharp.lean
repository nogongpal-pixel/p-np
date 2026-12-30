import PNP.PureBalanceBlocks

/-!
# Certificate covers at a larger scale for the same family

Let K = 2^floor(n/4). At a given length a circuit bound on V gives
D = need n (layerCost n (v+1)) 1, where v bounds the number of gates.
If V is sound, every covering list of length t satisfies K^3 < t*D
once 2D ≤ K. For a small verifier and polynomial certificate
length the cost is polynomial in n. This is a bound on common lists
covering the selected positive sample.

For a complete polynomial-time verifier with certificate length q(n)
the bound implies K^3 < 2^q(n)*D(n) eventually. This remains consistent
with linear certificate length and does not settle NP membership.
-/

namespace PNP.Pure.Balance

open Tape Vote

variable {n b t u s k v : Nat} {V : Family} {q P : Nat → Nat}

theorem left_scale {x y : Nat} (h : x ≤ b*y) (a : Nat) : a*x ≤ b*(a*y) :=
  Nat.le_trans (Nat.mul_le_mul_left _ h) (Nat.le_of_eq (swap_left _ _ _))

theorem square_scale (k z : Nat) :
    (k+k)*((k+k)*z) = k*k*((1+1)*((1+1)*z)) :=
  have eq : (k+k)*(k+k) = k*k*((1+1)*(1+1)) :=
    (times (Nat.mul_two _).symm (Nat.mul_two _).symm).trans (rectangle _ _ _ _)
  (reassociate _ _ _).symm.trans <| (times eq rfl).trans <|
    (reassociate _ _ _).trans (times rfl (reassociate _ _ _))

/-- The test budget scales by b while the comparison parameter k contributes a square. -/
theorem need_linear (n k : Nat) (pos : 0 < b) (le : s ≤ b*u) :
    need n s k ≤ k*k*(b*need n u 1) :=
  let a := Catalogue.ceiling n s
  let c := Catalogue.ceiling n u
  have size := ceiling_scales n pos le
  have small : a+a+1 ≤ b*(c+c+1) :=
    Nat.le_trans (Nat.add_le_add (Nat.add_le_add size size) (Nat.le_mul_of_pos_left 1 pos))
      (Nat.le_of_eq ((add_eq (Nat.mul_add _ _ _).symm rfl).trans (Nat.mul_add _ _ _).symm))
  have mass : amount n s k ≤ k*k*(b*amount n u 1) :=
    Nat.le_trans (Nat.le_of_eq (square_scale k (a+a+1)))
      (Nat.mul_le_mul_left _ (left_scale (left_scale small 2) 2))
  have supp : support n s k ≤ k*k*(b*support n u 1) :=
    Nat.le_trans (Nat.add_le_add mass mass) <| Nat.le_of_eq
      ((Nat.mul_add _ _ _).symm.trans (times rfl (Nat.mul_add _ _ _).symm))
  Nat.le_trans (Nat.mul_le_mul_right _ supp) <| Nat.le_of_eq
    ((reassociate _ _ _).trans (times rfl (reassociate _ _ _)))

theorem per_block (n v : Nat) (pos : 0 < b) :
    layerCost n ((v+1)*b) ≤ b*layerCost n (v+1) :=
  have mul : 2*((v+1)*b) = b*(2*(v+1)) :=
    (times rfl (Nat.mul_comm _ _)).trans (swap_left _ _ _)
  Nat.le_trans (Nat.add_le_add (Nat.le_of_eq mul) (Nat.le_mul_of_pos_left _ pos))
    (Nat.le_of_eq (Nat.mul_add _ _ _).symm)

theorem square_four (k : Nat) : k*k*(k*k) = k^4 :=
  (reassociate _ _ _).symm.trans (times (times (times (Nat.one_mul k).symm rfl) rfl) rfl)

def charge (n v : Nat) := need n (layerCost n (v+1)) 1

theorem room_block (pos : 0 < b) (le : b*charge n v ≤ turns n * turns n) :
    Enough n (layerCost n ((v+1)*b)) (turns n) :=
  let k := turns n
  have fit : need n (layerCost n ((v+1)*b)) k ≤ 2^n :=
    Nat.le_trans (need_linear n k pos (per_block n v pos)) <|
      Nat.le_trans (Nat.mul_le_mul_left _ le) <|
        Nat.le_trans (Nat.le_of_eq (square_four _)) (fourth n)
  have layer_ok := Nat.le_of_mul_le_mul_right (Nat.le_trans fit (populated n)) (Nat.zero_lt_succ _)
  ⟨below_limit layer_ok,layer_ok⟩

/-- The width b stays positive, even when t is zero. -/
theorem round_blocks {r : Nat} (pos : 0 < r) :
    ∀ t : Nat, ∃ b, 0 < b ∧ t ≤ r*b ∧ r*b ≤ t+r
  | 0 => ⟨1, Nat.zero_lt_succ _, Nat.zero_le _,
      Nat.le_of_eq ((Nat.mul_one _).trans (Nat.zero_add _).symm)⟩
  | t+1 => (round_blocks pos t).elim fun b h =>
    (Nat.lt_or_eq_of_le h.2.1).elim
      (fun lt => ⟨b, h.1, lt, Nat.le_trans h.2.2 (Nat.add_le_add_right (Nat.le_succ _) _)⟩)
      (fun eq =>
        have step : r*(b+1) = t+r := congrArg (·+r) eq.symm
        ⟨b+1, Nat.zero_lt_succ _, Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_right pos) step.symm,
          Nat.le_trans (Nat.le_of_eq step) (Nat.add_le_add_right (Nat.le_succ _) _)⟩)

theorem product_sum (x y z : Nat) : (x+y)*z = x*z + y*z :=
  (Nat.mul_comm _ _).trans <| (Nat.mul_add _ _ _).trans (add_eq (Nat.mul_comm _ _) (Nat.mul_comm _ _))

theorem cubic_cap {D : Nat} (pos : 0 < k) (small : D+D ≤ k) (cap : t*D ≤ k*k*k)
    (rounded : (k+k)*b ≤ t+(k+k)) : b*D ≤ k*k :=
  have paid : (k+k)*D ≤ k*k*k :=
    Nat.le_trans (Nat.le_of_eq ((product_sum _ _ _).trans (Nat.mul_add _ _ _).symm))
      (Nat.le_trans (Nat.mul_le_mul_left _ small) (Nat.le_mul_of_pos_right _ pos))
  have eq : k*k*k+k*k*k = (k+k)*(k*k) :=
    (Nat.mul_add _ _ _).symm.trans (Nat.mul_comm _ _)
  have bound : (k+k)*(b*D) ≤ (k+k)*(k*k) :=
    Nat.le_trans (Nat.le_of_eq (reassociate _ _ _).symm) <|
    Nat.le_trans (Nat.mul_le_mul_right D rounded) <|
    Nat.le_trans (Nat.le_of_eq (product_sum _ _ _)) <|
    Nat.le_trans (Nat.add_le_add cap paid) (Nat.le_of_eq eq)
  Nat.le_of_mul_le_mul_left bound (Nat.lt_of_lt_of_le pos (Nat.le_add_right _ _))

/-- The finite version of the block argument only needs soundness at this length. -/
theorem finite_blocks {m : Nat} {p : Program (Fin (n+m))}
    (sound : ∀ x : Word n, ∀ y : Word m, V (n+m) (append x y) → family n x)
    (size : p.size ≤ v) (sol : Solves p (V (n+m)))
    (room : Enough n (layerCost n ((v+1)*b)) (turns n))
    (T : Batch (Fin m)) (cover : Covers V n T) :
    rate n * b < T.length :=
  have sides := counts (optimal room).2
  have low : ∀ L : Batch (Fin m), L.length ≤ b →
      ∃ r : Program (Fin n), Solves r (accepts V L) ∧
        rate n * hits (positive n) (output r) < massAt n :=
    fun L short => (unite p sol L).elim fun r h =>
      have near := hard_sample room r (Nat.le_trans h.1 (Nat.mul_le_mul (Nat.succ_le_succ size) short))
      ⟨r,h.2,unbalanced near sides.2 fun x yes =>
        ((h.2 x).mpr yes).elim fun y hy => sound x y hy.2⟩
  Nat.lt_of_not_ge fun short =>
    (block_sum low (turns n + height n) T short).elim fun g h =>
      have full : hits (positive n) g = massAt n :=
        (Cone.full _ fun x mem => h.1 x (cover x mem)).trans sides.1
      Nat.ne_of_lt h.2 (congrArg (rate n * ·) full)

theorem cube_product (k : Nat) : k^3 = k*k*k :=
  times (times (Nat.one_mul k) rfl) rfl

/-- A single-length lower bound. The witness width m and program p need no polynomial bounds. -/
theorem finite_cover {m : Nat} {p : Program (Fin (n+m))}
    (sound : ∀ x : Word n, ∀ y : Word m, V (n+m) (append x y) → family n x)
    (size : p.size ≤ v) (sol : Solves p (V (n+m)))
    (room : charge n v + charge n v ≤ turns n)
    (T : Batch (Fin m)) (cover : Covers V n T) :
    (turns n)^3 < T.length * charge n v :=
  Nat.lt_of_not_ge fun small =>
    (round_blocks (r := rate n) (Nat.zero_lt_succ _) T.length).elim fun _ h =>
      have paid := cubic_cap (Nat.zero_lt_succ _) room
        (Nat.le_trans small (Nat.le_of_eq (cube_product _))) h.2.2
      Nat.not_le_of_lt (finite_blocks sound size sol (room_block h.1 paid) T cover) h.2.1

theorem charge_polynomial (size : Poly P) (len : Poly q) :
    Poly (fun n => charge n (P (n+q n))) :=
  poly_need (((size.compose (Poly.variableN.add len)).add (.constant 1)).layer) (.constant 1)

/-- The polynomial D is fixed before choosing a length or a covering list. -/
theorem sharp_cover (small : Small V) (len : Poly q) (sound : Sound V q) :
    ∃ D, Poly D ∧ ∃ a, ∀ n, a ≤ n → ∀ T : Batch (Fin (q n)),
      Covers V n T → (turns n)^3 < T.length * D n :=
  small.elim fun _ h =>
    have poly := charge_polynomial h.1 len
    (grows_past (poly.add poly)).elim fun a room =>
      ⟨_, poly, a, fun n ge T cover => (h.2 (n+q n)).elim fun _ hp =>
        finite_cover (sound n) hp.1 hp.2 (room n ge) T cover⟩

theorem sharp_witnesses (check : InP V) (len : Poly q)
    (spec : ∀ n (x : Word n), family n x ↔ ∃ y : Word (q n), V (n+q n) (append x y)) :
    ∃ D, Poly D ∧ ∃ a, ∀ n, a ≤ n → (turns n)^3 < 2^q n * D n :=
  have small := p_subset_small check
  have sound : Sound V q := fun n x y yes => (spec n x).mpr ⟨y,yes⟩
  (sharp_cover small len sound).elim fun D h =>
    h.2.elim fun a all => ⟨D,h.1,a,fun n ge => Nat.lt_of_lt_of_eq
      (all n ge _ (full_cover (q := q) small n fun x => (spec n x).mp))
      (times (word_count _) rfl)⟩

theorem bit_penalty {w d j D : Nat} (cost : D ≤ n^d) (scale : n ≤ 2^j)
    (high : (turns n)^3 < 2^w * D) : quarter n * 3 < w + j*d :=
  have eq : 2^(quarter n * 3) = (turns n)^3 :=
    (power_power 2 _ _).symm.trans (congrArg (·^3) (turns_eq n).symm)
  have upper : D ≤ 2^(j*d) :=
    Nat.le_trans cost <| Nat.le_trans (Nat.pow_le_pow_left scale _) (Nat.le_of_eq (power_power _ _ _))
  have gap : 2^(quarter n * 3) < 2^(w + j*d) :=
    Nat.lt_of_le_of_lt (Nat.le_of_eq eq) <| Nat.lt_of_lt_of_le high <|
      Nat.le_trans (Nat.mul_le_mul_left _ upper) (Nat.le_of_eq (powers _ _ _))
  Nat.lt_of_not_ge fun le => Nat.not_le_of_lt gap (Nat.pow_le_pow_right (Nat.zero_lt_succ _) le)

/-- Taking j to be the least natural with n ≤ 2^j gives a logarithmic loss. -/
theorem sharp_bits (check : InP V) (len : Poly q)
    (spec : ∀ n (x : Word n), family n x ↔ ∃ y : Word (q n), V (n+q n) (append x y)) :
    ∃ d a : Nat, ∀ n, a ≤ n → ∀ j : Nat, n ≤ 2^j → quarter n * 3 < q n + j*d :=
  (sharp_witnesses check len spec).elim fun _ h =>
    h.2.elim fun b high =>
    h.1.eventual.elim fun d hd => hd.elim fun c cost =>
      ⟨d,b+c,fun n ge _ scale =>
        bit_penalty (cost n (Nat.le_trans (Nat.le_add_left _ _) ge)) scale
          (high n (Nat.le_trans (Nat.le_add_right _ _) ge))⟩

end PNP.Pure.Balance

#print axioms PNP.Pure.Balance.left_scale
#print axioms PNP.Pure.Balance.square_scale
#print axioms PNP.Pure.Balance.need_linear
#print axioms PNP.Pure.Balance.per_block
#print axioms PNP.Pure.Balance.square_four
#print axioms PNP.Pure.Balance.room_block
#print axioms PNP.Pure.Balance.round_blocks
#print axioms PNP.Pure.Balance.product_sum
#print axioms PNP.Pure.Balance.cubic_cap
#print axioms PNP.Pure.Balance.finite_blocks
#print axioms PNP.Pure.Balance.cube_product
#print axioms PNP.Pure.Balance.finite_cover
#print axioms PNP.Pure.Balance.charge_polynomial
#print axioms PNP.Pure.Balance.sharp_cover
#print axioms PNP.Pure.Balance.sharp_witnesses
#print axioms PNP.Pure.Balance.bit_penalty
#print axioms PNP.Pure.Balance.sharp_bits
