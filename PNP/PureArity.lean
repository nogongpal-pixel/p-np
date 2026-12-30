import PNP.PureArityPotential

/-!
# A joint bound on inversions, gate count, and certificate support

For k true-to-false transitions on a rising chain, r supporting witness
pins and a inversions, k + 2^r is at most 2^(r+a). If all n input pins
are essential, r can be chosen so n + r + a is at most size + 1.
In particular the certificate can be arbitrarily long. All bounds are
finite and use actual chains and actual supports.
-/

namespace PNP.Pure.Arity

open Tape Hostile

variable {n q k d : Nat} {f : Word n → Prop} {p : Program (Fin (n+q))}
variable {x : Nat → Word n} {Y : List (Fin q)}

def Drops (f : Word n → Prop) (x : Nat → Word n) (k : Nat) :=
  ∀ i, i < k → ∃ z, Sub (x i) z ∧ Sub z (x (i+1)) ∧ f z ∧ ¬f (x (i+1))

theorem pays_for {ρ : Word n → Nat} (pays : Pays f ρ) (x : Nat → Word n) :
    ∀ k, Drops f x k → k ≤ ρ (x k)
  | 0, _ => Nat.zero_le _
  | k+1, steps =>
    have previous := pays_for pays x k (fun i hi => steps i (Nat.lt_succ_of_lt hi))
    (steps k (Nat.lt_succ_self _)).elim fun _ hz =>
      have start := Nat.le_trans previous (pays _ _ hz.1).1
      Nat.lt_of_le_of_lt start ((pays _ _ hz.2.1).2 hz.2.2.1 hz.2.2.2)

theorem support_bound (spec : Checks p f) (support : WitnessSupport n q p Y)
    (steps : Drops f x k) : k + 2^Y.length ≤ 2^(Y.length+p.negs) :=
  Nat.le_trans (Nat.add_le_add_right (pays_for (potential_pays spec support) x k steps) _)
    (capped p Y (x k))

theorem all_certificates (n q : Nat) (p : Program (Fin (n+q))) :
    WitnessSupport n q p (positions q) :=
  fun _ _ _ eq => program_respects p (same_append (fun _ => rfl)
    (fun i => eq i (positions_all q i)))

theorem width_limit (spec : Checks p f) (steps : Drops f x k) :
    k + 2^q ≤ 2^(q+p.negs) :=
  have eq := positions_length q
  have low := support_bound spec (all_certificates n q p) steps
  Nat.le_trans (Nat.le_of_eq (congrArg (fun r => k + 2^r) eq.symm)) <|
    Nat.le_trans low (Nat.le_of_eq (congrArg (fun r => 2^(r+p.negs)) eq))

theorem projection_bound (spec : Checks p f) (essential : FullArity f)
    (steps : Drops f x k) :
    ∃ Y : List (Fin q), Y.Nodup ∧ Y.length ≤ q ∧ WitnessSupport n q p Y ∧
      n + Y.length + p.negs ≤ p.size + 1 ∧ k + 2^Y.length ≤ 2^(Y.length+p.negs) :=
  (width_bound spec essential).elim fun B hb =>
    ⟨B, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, support_bound spec hb.2.2.1 steps⟩

theorem eliminate_support (spec : Checks p f) (essential : FullArity f)
    (steps : Drops f x k) :
    ∃ r, r ≤ q ∧ n+r+p.negs ≤ p.size+1 ∧ k+2^r ≤ 2^(r+p.negs) :=
  (projection_bound spec essential steps).elim fun B hb =>
    ⟨B.length, hb.2.1, hb.2.2.2⟩

theorem gate_count {r a budget : Nat} (cost : n+r+a ≤ budget)
    (space : k + 2^r ≤ 2^(r+a)) (many : 2^d ≤ k) : n+d+1 ≤ budget :=
  have strict : 2^d < 2^(r+a) :=
    Nat.lt_of_le_of_lt many <| Nat.lt_of_lt_of_le
      (Nat.lt_add_of_pos_right (Nat.pow_pos (Nat.zero_lt_succ _))) space
  have lt : d < r+a := Nat.lt_of_not_ge fun bad =>
    Nat.not_le_of_lt strict (Nat.pow_le_pow_right (Nat.zero_lt_succ _) bad)
  have limit : n+(r+a) ≤ budget :=
    Nat.le_trans (Nat.le_of_eq (Nat.add_assoc _ _ _).symm) cost
  Nat.le_trans (Nat.add_le_add_left lt n) limit

theorem gate_bound (spec : Checks p f) (essential : FullArity f)
    (steps : Drops f x k) (many : 2^d ≤ k) : n+d ≤ p.size :=
  (eliminate_support spec essential steps).elim fun _ hr =>
    Nat.le_of_succ_le_succ (gate_count hr.2.1 hr.2.2 many)

theorem drop_suffix {a b c : Nat} (h : a+c ≤ b+c) : a ≤ b :=
  Nat.le_of_not_lt fun bad => Nat.not_le_of_lt (Nat.add_lt_add_right bad c) h

theorem zero_drops (spec : Checks p f) (no : p.negs = 0) (steps : Drops f x k) :
    k = 0 :=
  have eq : 2^(q+p.negs) = 0+2^q :=
    (congrArg (fun i => 2^(q+i)) no).trans (Nat.zero_add _).symm
  Nat.le_antisymm (drop_suffix
    (Nat.le_trans (width_limit spec steps) (Nat.le_of_eq eq))) (Nat.zero_le _)

theorem single_bound (spec : Checks p f) (one : p.negs = 1)
    (support : WitnessSupport n q p Y) (steps : Drops f x k) : k ≤ 2^Y.length :=
  have eq : 2^(Y.length+p.negs) = 2^Y.length + 2^Y.length :=
    (congrArg (fun i => 2^(Y.length+i)) one).trans (Nat.mul_two _)
  drop_suffix
    (Nat.le_trans (support_bound spec support steps) (Nat.le_of_eq eq))

theorem single_width (spec : Checks p f) (one : p.negs = 1) (steps : Drops f x k) :
    k ≤ 2^q :=
  have eq : 2^(q+p.negs) = 2^q + 2^q :=
    (congrArg (fun i => 2^(q+i)) one).trans (Nat.mul_two _)
  drop_suffix
    (Nat.le_trans (width_limit spec steps) (Nat.le_of_eq eq))

theorem ordinary_bound {r : Program (Fin n)} (sol : Solves r f) (steps : Drops f x k) :
    k < 2^r.negs :=
  have eq : 2^(0+r.negs) = 2^r.negs := congrArg (2^·) (Nat.zero_add _)
  Nat.le_trans (width_limit (no_witness sol) steps) (Nat.le_of_eq eq)

end PNP.Pure.Arity

#print axioms PNP.Pure.Arity.pays_for
#print axioms PNP.Pure.Arity.support_bound
#print axioms PNP.Pure.Arity.all_certificates
#print axioms PNP.Pure.Arity.width_limit
#print axioms PNP.Pure.Arity.projection_bound
#print axioms PNP.Pure.Arity.eliminate_support
#print axioms PNP.Pure.Arity.gate_count
#print axioms PNP.Pure.Arity.gate_bound
#print axioms PNP.Pure.Arity.drop_suffix
#print axioms PNP.Pure.Arity.zero_drops
#print axioms PNP.Pure.Arity.single_bound
#print axioms PNP.Pure.Arity.single_width
#print axioms PNP.Pure.Arity.ordinary_bound
