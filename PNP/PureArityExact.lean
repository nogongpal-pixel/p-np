import PNP.PureArityBlocks

/-!
# Exact inversion and certificate tradeoff at every even length

For the fixed initial-run parity language at length 2m, the bound
m + 2^r ≤ 2^(r+a) characterizes the existence of a verifier with
at most a inversions and at most r supporting certificate bits.
The general gate count is unrestricted in this equivalence.
-/

namespace PNP.Pure.Arity

open Tape Hostile Alternating

variable {m r t a : Nat}

theorem widen (h : m + 2^r ≤ 2^(r+a)) (le : r ≤ t) : m + 2^t ≤ 2^(t+a) :=
  Nat.le.rec (motive := fun s _ => m + 2^s ≤ 2^(s+a)) h
    (fun {s} _ ih =>
      have extra : 2^s ≤ 2^(s+a) := Nat.pow_le_pow_right
        (Nat.zero_lt_succ _) (Nat.le_add_right _ _)
      have left : m + 2^(s+1) = m+2^s+2^s :=
        (congrArg (m + ·) (Nat.mul_two _)).trans (Nat.add_assoc _ _ _).symm
      have right : 2^(s+a) + 2^(s+a) = 2^(s+1+a) :=
        (Nat.mul_two _).symm.trans (congrArg (2^·) (Nat.succ_add s a).symm)
      Nat.le_trans (Nat.le_of_eq left) <|
        Nat.le_trans (Nat.add_le_add ih extra) (Nat.le_of_eq right)) le

theorem finite_exact (m q a : Nat) :
    (∃ p : Program (Fin (m+m+q)), p.negs = a ∧ Checks p (Alternating.language (m+m))) ↔
      m + 2^q ≤ 2^(q+a) :=
  ⟨fun yes => yes.elim fun _ h =>
    Nat.le_trans (width_limit h.2 (drops_prefix (Nat.le_refl _)))
      (Nat.le_of_eq (congrArg (fun i => 2^(q+i)) h.1)),
   alternating_levels⟩

theorem inversion_exact (m q a : Nat) :
    (∃ p : Program (Fin (m+m+q)), p.negs ≤ a ∧ Checks p (Alternating.language (m+m))) ↔
      m + 2^q ≤ 2^(q+a) :=
  ⟨fun yes => yes.elim fun _ h =>
    Nat.le_trans (width_limit h.2 (drops_prefix (Nat.le_refl _)))
      (Nat.pow_le_pow_right (Nat.zero_lt_succ _) (Nat.add_le_add_left h.1 q)),
   fun room => (alternating_levels room).elim fun p h => ⟨p,Nat.le_of_eq h.1,h.2⟩⟩

theorem tradeoff_exact (m r a : Nat) :
    (∃ q, ∃ p : Program (Fin (m+m+q)), ∃ Y : List (Fin q),
       p.negs ≤ a ∧ Checks p (Alternating.language (m+m)) ∧
       WitnessSupport (m+m) q p Y ∧ Y.length ≤ r) ↔ m + 2^r ≤ 2^(r+a) :=
  ⟨fun yes => yes.elim fun _ h => h.elim fun _ hp => hp.elim fun _ hy =>
    have bound := support_bound hy.2.1 hy.2.2.1 (drops_prefix (Nat.le_refl _))
    Nat.le_trans (widen bound hy.2.2.2)
      (Nat.pow_le_pow_right (Nat.zero_lt_succ _) (Nat.add_le_add_left hy.1 r)),
   fun room => (alternating_levels room).elim fun p hp =>
     ⟨r, p, positions r, Nat.le_of_eq hp.1, hp.2, all_certificates _ _ _,
       Nat.le_of_eq (positions_length r)⟩⟩

theorem deterministic_exact (m a : Nat) :
    (∃ p : Program (Fin (m+m)), p.negs ≤ a ∧ Solves p (Alternating.language (m+m))) ↔
      m < 2^a :=
  ⟨fun yes => yes.elim fun _ h =>
    Nat.lt_of_lt_of_le (ordinary_bound h.2 (drops_prefix (Nat.le_refl _)))
      (Nat.pow_le_pow_right (Nat.zero_lt_succ _) h.1),
   fun lt =>
     have room : m + 2^0 ≤ 2^(0+a) :=
       Nat.le_trans lt (Nat.le_of_eq (congrArg (2^·) (Nat.zero_add _).symm))
     ((inversion_exact _ _ _).mpr room).elim fun p hp =>
       ⟨p,hp.1,fun x => (hp.2 x).trans
         ⟨fun yes => yes.elim fun _ hit => hit, fun hit => ⟨fun _ => false,hit⟩⟩⟩⟩

theorem widen_strict (positive : 0 < m) (h : m + 2^r ≤ 2^(r+a))
    (lt : r < t) : m + 2^t < 2^(t+a) :=
  have extra : 2^r+1 ≤ 2^(r+a) :=
    Nat.le_trans (Nat.le_of_eq (Nat.add_comm _ _))
      (Nat.le_trans (Nat.add_le_add_right positive _) h)
  have left : m + 2^(r+1) = m+2^r+2^r :=
    (congrArg (m + ·) (Nat.mul_two _)).trans (Nat.add_assoc _ _ _).symm
  have right : 2^(r+a) + 2^(r+a) = 2^(r+1+a) :=
    (Nat.mul_two _).symm.trans (congrArg (2^·) (Nat.succ_add r a).symm)
  have stronger : m+1+2^(r+1) ≤ 2^(r+1+a) :=
    Nat.le_trans (Nat.le_of_eq (Nat.succ_add _ _)) <|
      Nat.le_trans (Nat.le_of_eq (congrArg Nat.succ left)) <|
        Nat.le_trans (Nat.add_le_add h extra) (Nat.le_of_eq right)
  Nat.le_trans (Nat.le_of_eq (Nat.succ_add _ _).symm) (widen stronger lt)

theorem saturated {q : Nat} {p : Program (Fin (m+m+q))} {Y : List (Fin q)}
    (positive : 0 < m) (tight : m+2^r = 2^(r+a))
    (spec : Checks p (Alternating.language (m+m))) (keep : WitnessSupport (m+m) q p Y)
    (inv : p.negs ≤ a) (width : Y.length ≤ r) : p.negs = a ∧ Y.length = r :=
  have bound := support_bound spec keep (drops_prefix (Nat.le_refl _))
  have cost := exponent_order (Nat.le_trans (Nat.le_of_eq tight.symm) (widen bound width))
  have need : a ≤ p.negs := Nat.le_of_not_lt fun bad =>
    Nat.not_le_of_lt (Nat.add_lt_add_left bad r) cost
  have eq := Nat.le_antisymm inv need
  have low : r ≤ Y.length := Nat.le_of_not_lt fun bad =>
    have strict := widen_strict positive bound bad
    Nat.not_le_of_lt strict (Nat.le_of_eq
      ((congrArg (fun i => 2^(r+i)) eq).trans tight.symm))
  ⟨eq,Nat.le_antisymm width low⟩

theorem every_budget (q a : Nat) :
    ∃ m, m+2^q = 2^(q+a) ∧
      (∃ p : Program (Fin (m+m+q)), p.negs = a ∧ Checks p (Alternating.language (m+m))) ∧
      Drops (Alternating.language (m+m)) (path (m+m)) m ∧
      (∀ k x, Drops (Alternating.language (m+m)) x k → k ≤ m) :=
  have le : 2^q ≤ 2^(q+a) :=
    Nat.pow_le_pow_right (Nat.zero_lt_succ _) (Nat.le_add_right _ _)
  (difference le).elim fun m hm =>
    have tight := (Nat.add_comm m (2^q)).trans hm.symm
    have existsP := alternating_levels (Nat.le_of_eq tight)
    ⟨m,tight,existsP,drops_prefix (Nat.le_refl _),fun _ _ steps =>
      existsP.elim fun _ hp =>
        have cap := width_limit hp.2 steps
        drop_suffix (Nat.le_trans cap (Nat.le_of_eq
          ((congrArg (fun i => 2^(q+i)) hp.1).trans tight.symm)))⟩

theorem saturated_size {q : Nat} {p : Program (Fin (m+m+q))}
    (tight : m + 2^(r+1) = 2^(r+1+(a+1)))
    (spec : Checks p (Alternating.language (m+m))) :
    m+m+(r+1)+a ≤ p.size ∧ (p.negs ≤ a+1 → m+m+(r+1)+(a+1) ≤ p.size) :=
  have many : 2^(r+1+a) ≤ m :=
    have low : 2^(r+1) ≤ 2^(r+1+a) :=
      Nat.pow_le_pow_right (Nat.zero_lt_succ _) (Nat.le_add_right _ _)
    drop_suffix (Nat.le_trans (Nat.add_le_add_left low (2^(r+1+a)))
      (Nat.le_of_eq ((Nat.mul_two _).symm.trans tight.symm)))
  have steps := drops_prefix (Nat.le_refl (m+m))
  have back := Nat.le_of_eq (Nat.add_assoc (m+m) (r+1) a)
  ⟨Nat.le_trans back (gate_bound spec (all_bits _) steps many),
   fun cap =>
     have le : a+1 ≤ r+1+a :=
       Nat.le_trans (Nat.succ_le_succ (Nat.le_add_left _ _))
         (Nat.le_of_eq (Nat.succ_add _ _).symm)
     have excess := Nat.le_trans
       (Nat.pow_le_pow_right (Nat.zero_lt_succ _) (Nat.le_trans cap le)) many
     Nat.le_trans (Nat.succ_le_succ back) (strict_gate_bound spec (all_bits _) steps excess many)⟩

end PNP.Pure.Arity

#print axioms PNP.Pure.Arity.widen
#print axioms PNP.Pure.Arity.finite_exact
#print axioms PNP.Pure.Arity.inversion_exact
#print axioms PNP.Pure.Arity.tradeoff_exact
#print axioms PNP.Pure.Arity.deterministic_exact
#print axioms PNP.Pure.Arity.widen_strict
#print axioms PNP.Pure.Arity.saturated
#print axioms PNP.Pure.Arity.every_budget
#print axioms PNP.Pure.Arity.saturated_size
