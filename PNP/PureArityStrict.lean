import PNP.PureArityShort

/-!
# An extra gate if descents exceed the deterministic budget

When each wire has a preferred direction, one fixed certificate suffices
for every input. Thus if the number of descents is at least 2^a where
a is the inversion count, the shorter support bound must hold.
-/

namespace PNP.Pure.Arity

open Tape Hostile

variable {n q k d : Nat} {f : Word n → Prop} {p : Program (Fin (n+q))}
variable {x : Nat → Word n}

def suffix (n q : Nat) (v : Word (n+q)) : Word q :=
  fun j => v ⟨n+j.val, Nat.add_lt_add_left j.isLt n⟩

theorem winning_suffix (v : Word (n+q)) (u : Word n) (y : Word q) :
    ∀ i, append u y i = v i → append u (suffix n q v) i = v i :=
  fun i hit => (Nat.lt_or_ge i.val n).elim
    (fun lt => (append_left u _ ⟨i.val,lt⟩).trans
      ((append_left u y ⟨i.val,lt⟩).symm.trans hit))
    (fun ge => (difference ge).elim fun j eq =>
      have lt : j < q := Nat.lt_of_add_lt_add_left
        (Nat.lt_of_le_of_lt (Nat.le_of_eq eq.symm) i.isLt)
      have idx : i = ⟨n+j,Nat.add_lt_add_left lt n⟩ := Fin.ext eq
      (congrArg (append u (suffix n q v)) idx).trans <|
        (append_right u _ j lt).trans (congrArg v idx.symm))

theorem fixed_certificate (spec : Checks p f) (fav : Preferred p) :
    ∃ y : Word q, ∀ u, f u ↔ output p (append u y) = true :=
  fav.elim fun v hv => ⟨suffix n q v, fun u =>
    ⟨fun yes => ((spec u).mp yes).elim fun y hy =>
       hv _ _ (winning_suffix v u y) hy,
     fun hit => (spec u).mpr ⟨_,hit⟩⟩⟩

theorem preferred_bound (spec : Checks p f) (fav : Preferred p)
    (steps : Drops f x k) : k < 2^p.negs :=
  (fixed_certificate spec fav).elim fun y hy =>
    have pays : Pays f (fun u => rank p (append u y)) :=
      fun a b le => ⟨rank_increasing p (same_suffix le y), fun yes no =>
        strict_rank p (same_suffix le y) ((hy a).mp yes) (fun hit => no ((hy b).mpr hit))⟩
    Nat.lt_of_le_of_lt (pays_for pays x k steps) (rank_bound p _)

theorem requires_sharing (spec : Checks p f) (steps : Drops f x k)
    (excess : 2^p.negs ≤ k) : Short p :=
  (short_or_preferred p).elim id fun fav =>
    False.elim (Nat.not_le_of_lt (preferred_bound spec fav steps) excess)

theorem strict_projection (spec : Checks p f) (essential : FullArity f)
    (steps : Drops f x k) (excess : 2^p.negs ≤ k) :
    ∃ Y : List (Fin q), Y.Nodup ∧ Y.length ≤ q ∧ WitnessSupport n q p Y ∧
      n + Y.length + p.negs ≤ p.size ∧ k + 2^Y.length ≤ 2^(Y.length+p.negs) :=
  (width_budget spec essential (requires_sharing spec steps excess)).elim fun Y hy =>
    ⟨Y, hy.1, hy.2.1, hy.2.2.1, hy.2.2.2, support_bound spec hy.2.2.1 steps⟩

theorem strict_gate_bound (spec : Checks p f) (essential : FullArity f)
    (steps : Drops f x k) (excess : 2^p.negs ≤ k) (many : 2^d ≤ k) :
    n+d+1 ≤ p.size :=
  (strict_projection spec essential steps excess).elim fun _ hy =>
    gate_count hy.2.2.2.1 hy.2.2.2.2 many

theorem single_sharp_sizing (spec : Checks p f) (essential : FullArity f)
    (steps : Drops f x k) (one : p.negs = 1) (many : 2^d < k) : n+d+2 ≤ p.size :=
  have two : 2 ≤ k := Nat.lt_of_le_of_lt (Nat.pow_pos (Nat.zero_lt_succ _)) many
  have excess : 2^p.negs ≤ k := Nat.le_trans (Nat.le_of_eq (congrArg (2^·) one)) two
  (strict_projection spec essential steps excess).elim fun Y hy =>
    have strict : 2^d < 2^Y.length :=
      Nat.lt_of_lt_of_le many (single_bound spec one hy.2.2.1 steps)
    have lt : d < Y.length := Nat.lt_of_not_ge fun bad =>
      Nat.not_le_of_lt strict (Nat.pow_le_pow_right (Nat.zero_lt_succ _) bad)
    Nat.le_trans (Nat.succ_le_succ (Nat.add_le_add_left lt n)) <|
      Nat.le_trans (Nat.le_of_eq (congrArg (n + Y.length + ·) one.symm)) hy.2.2.2.1

end PNP.Pure.Arity

#print axioms PNP.Pure.Arity.winning_suffix
#print axioms PNP.Pure.Arity.fixed_certificate
#print axioms PNP.Pure.Arity.preferred_bound
#print axioms PNP.Pure.Arity.requires_sharing
#print axioms PNP.Pure.Arity.strict_projection
#print axioms PNP.Pure.Arity.strict_gate_bound
#print axioms PNP.Pure.Arity.single_sharp_sizing
