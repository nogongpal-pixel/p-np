import PNP.PureBalanceWitnesses

/-!
# From a bound on short certificate lists to a larger cover bound

Set K = 2^floor(n/4), r = 2*K and b = K*S(n) for a polynomial S.
A list of at most r*b certificates splits into r lists of at most b.
If each accepts strictly less than a 1/r fraction of the positive
sample, even their union fails to cover it. The resulting lower bound
on the number of certificate strings still allows polynomial bit length.
-/

namespace PNP.Pure.Balance

open Tape

variable {n m b : Nat} {V : Family} {q S : Nat → Nat}

theorem split_batch {X : Type} {a : Nat} : ∀ (b : Nat) (T : List X), T.length ≤ a+b →
    ∃ L R : List X, T = L ++ R ∧ L.length ≤ b ∧ R.length ≤ a
  | 0, T, h => ⟨[], T, rfl, Nat.le_refl _, h⟩
  | _+1, [], _ => ⟨[], [], rfl, Nat.zero_le _, Nat.zero_le _⟩
  | b+1, x::xs, h =>
    (split_batch b xs (Nat.le_of_succ_le_succ h)).elim fun L hL =>
      hL.elim fun R p => ⟨x::L, R, congrArg (x::·) p.1, Nat.succ_le_succ p.2.1, p.2.2⟩

theorem or_point (a b : Bool) : bit (a || b) ≤ bit a + bit b :=
  match a, b with
  | false, false | false, true | true, false => Nat.le_refl _
  | true, true => Nat.le_succ _

theorem or_hits {W : Type} (g h : Input W → Bool) : ∀ A : Batch W,
    hits A (fun x => g x || h x) ≤ hits A g + hits A h
  | [] => Nat.le_refl _
  | x::xs => Nat.le_trans (Nat.add_le_add (or_hits g h xs) (or_point (g x) (h x)))
      (Nat.le_of_eq (Vote.sum_grid _ _ _ _))

theorem accept_append {L R : Batch (Fin m)} {g h : Word n → Bool}
    (left : ∀ x, accepts V L x → g x = true) (right : ∀ x, accepts V R x → h x = true) :
    ∀ x, accepts V (L ++ R) x → (g x || h x) = true :=
  fun x ok => ok.elim fun y p => (or_bit _ _).mp <| (Catalogue.split_mem p.1).elim
    (fun mem => .inl (left x ⟨y,mem,p.2⟩))
    (fun mem => .inr (right x ⟨y,mem,p.2⟩))

/-- Count the covered inputs additively even if certificates or accepted sets overlap. -/
theorem block_sum
    (low : ∀ T : Batch (Fin m), T.length ≤ b →
      ∃ r : Program (Fin n), Solves r (accepts V T) ∧
        rate n * hits (positive n) (output r) < massAt n) :
    ∀ (d : Nat) (T : Batch (Fin m)), T.length ≤ (d+1)*b →
      ∃ g : Word n → Bool, (∀ x, accepts V T x → g x = true) ∧
        rate n * hits (positive n) g < (d+1)*massAt n
  | 0, T, cap =>
    (low T (Nat.le_trans cap (Nat.le_of_eq (Nat.one_mul _)))).elim fun p h =>
      ⟨output p, fun x => (h.1 x).mp, Nat.lt_of_lt_of_eq h.2 (Nat.one_mul _).symm⟩
  | d+1, T, cap =>
    have split := split_batch b T (Nat.le_trans cap (Nat.le_of_eq (Nat.succ_mul _ _)))
    split.elim fun L hl => hl.elim fun R parts =>
    (low L parts.2.1).elim fun p hp =>
    (block_sum low d R parts.2.2).elim fun g hg =>
      have pass := accept_append (fun x => (hp.1 x).mp) hg.1
      have small := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (rate n) (or_hits (output p) g (positive n)))
        (Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.mul_add _ _ _)) (Nat.add_lt_add hp.2 hg.2))
      have eq : massAt n + (d+1)*massAt n = (d+1+1)*massAt n :=
        (Nat.add_comm _ _).trans (Nat.succ_mul _ _).symm
      ⟨fun x => output p x || g x, parts.1.symm ▸ pass, Nat.lt_of_lt_of_eq small eq⟩

/-- The list must cover all selected positive inputs at this length. -/
theorem block_cover (small : Small V) (len : Poly q) (sound : Sound V q)
    (u : Poly S) :
    ∃ d, ∀ n, d ≤ n → ∀ T : Batch (Fin (q n)), Covers V n T →
      rate n * (turns n * S n) < T.length :=
  (tiny_fraction small len sound u).elim fun d all =>
    ⟨d, fun n ge T covers => Nat.lt_of_not_ge fun short =>
      have side := all n ge
      (block_sum side.2 (turns n + height n) T short).elim fun g h =>
        have full : hits (positive n) g = massAt n :=
          (Cone.full _ fun x mem => h.1 x (covers x mem)).trans side.1
        Nat.ne_of_lt h.2 (congrArg (rate n * ·) full)⟩

theorem block_witnesses (check : InP V) (len : Poly q)
    (spec : ∀ n (x : Word n), family n x ↔ ∃ y : Word (q n), V (n+q n) (append x y))
    (u : Poly S) :
    ∃ d, ∀ n, d ≤ n → rate n * (turns n * S n) < 2^q n :=
  have small := p_subset_small check
  have sound : Sound V q := fun n x y yes => (spec n x).mpr ⟨y,yes⟩
  (block_cover small len sound u).elim fun d all => ⟨d, fun n ge => Nat.lt_of_lt_of_eq
    (all n ge _ (full_cover (q := q) small n fun x => (spec n x).mp)) (word_count _)⟩

theorem block_power (n j : Nat) :
    rate n * (turns n * 2^j) = 2^(quarter n + quarter n + 1 + j) :=
  have sq : turns n * turns n = 2^(quarter n + quarter n) :=
    (Vote.times (turns_eq n) (turns_eq n)).trans (powers _ _ _)
  have scale : rate n * turns n = 2^(quarter n + quarter n + 1) :=
    (Nat.mul_comm _ _).trans <| (Nat.mul_add _ _ _).trans <|
      (add_eq sq sq).trans (Nat.mul_two _).symm
  (reassociate _ _ _).symm.trans ((Vote.times scale rfl).trans (powers _ _ _))

theorem witness_bits (check : InP V) (len : Poly q)
    (spec : ∀ n (x : Word n), family n x ↔ ∃ y : Word (q n), V (n+q n) (append x y))
    (j : Nat) :
    ∃ d, ∀ n, d ≤ n → quarter n + quarter n + 1 + j < q n :=
  (block_witnesses check len spec (Poly.constant (2^j))).elim fun d all =>
    ⟨d, fun n ge => Nat.lt_of_not_ge fun le =>
      Nat.not_le_of_lt (all n ge) (Nat.le_trans (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) le)
        (Nat.le_of_eq (block_power n j).symm))⟩

end PNP.Pure.Balance

#print axioms PNP.Pure.Balance.split_batch
#print axioms PNP.Pure.Balance.or_point
#print axioms PNP.Pure.Balance.or_hits
#print axioms PNP.Pure.Balance.accept_append
#print axioms PNP.Pure.Balance.block_sum
#print axioms PNP.Pure.Balance.block_cover
#print axioms PNP.Pure.Balance.block_witnesses
#print axioms PNP.Pure.Balance.block_power
#print axioms PNP.Pure.Balance.witness_bits
