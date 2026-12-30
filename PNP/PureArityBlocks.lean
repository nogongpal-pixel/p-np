import PNP.PureArityBands

/-!
# Exact odd stops in the grouped certificate example

Each odd position has a block and a remainder. At an odd stop the
corresponding remainder label is accepted. Conversely any accepted
label yields such a stop in its selected block.
-/

namespace PNP.Pure.Arity

open Tape Alternating Hostile

variable {n q K m b a : Nat} {label : Fin K → Word q}

theorem quotient_exists (positive : 0 < K) :
    ∀ t, ∃ i, ∃ j : Fin K, t = K*i+j.val
  | 0 => ⟨0,⟨0,positive⟩,rfl⟩
  | t+1 => (quotient_exists positive t).elim fun i hi => hi.elim fun j eq =>
    (Nat.lt_or_eq_of_le j.isLt).elim
      (fun lt => ⟨i,⟨j.val+1,lt⟩,congrArg Nat.succ eq⟩)
      (fun last => ⟨i+1,⟨0,positive⟩,
        (congrArg Nat.succ eq).trans (congrArg (K*i + ·) last)⟩)

theorem decompose_slot (positive : 0 < K) (room : m+K ≤ K*b) (t : Fin m) :
    ∃ i, i < b ∧ ∃ j : Fin K, t.val = K*i+j.val :=
  (quotient_exists positive t.val).elim fun i hi => hi.elim fun j eq =>
    have lt : i < b := Nat.lt_of_not_ge fun ge =>
      have bound : m ≤ K*i :=
        Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans room (Nat.mul_le_mul_left K ge))
      Nat.not_lt_of_ge (Nat.le_trans bound
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq eq.symm))) t.isLt
    ⟨i,lt,j,eq⟩

theorem bands_iff (positive : 0 < K) (room : m+K ≤ K*b)
    (order : ∀ i j, Sub (label i) (label j) → j.val ≤ i.val) (x : Word n) :
    OddStop m x ↔ ∃ y, Between b (band n m label 1) (band n m label 2) (x,y) :=
  ⟨fun yes => yes.elim fun t ht =>
    (decompose_slot positive room t).elim fun i hi => hi.2.elim fun j eq =>
      have start : Sub (prefixWord n (point K i j.val 1)) x :=
        show Sub (prefixWord n (K*i+j.val+(K*i+j.val)+1)) x from eq ▸ ht.1
      have finish : ¬Sub (prefixWord n (point K i j.val 2)) x :=
        show ¬Sub (prefixWord n (K*i+j.val+(K*i+j.val)+2)) x from eq ▸ ht.2
      ⟨label j,i,hi.1,⟨j,Nat.lt_of_le_of_lt (Nat.le_of_eq eq.symm) t.isLt,
          start,fun _ hit => hit⟩,
        fun no => no.elim fun l hl =>
          have le := Nat.add_le_add_left (order l j hl.2.2) (K*i)
          have bound := Nat.add_le_add_right (Nat.add_le_add le le) 2
          finish (fun a h => hl.2.1 a (prefix_order n bound a h))⟩,
   fun yes => yes.elim fun _ h => h.elim fun i hi => hi.2.1.elim fun j hj =>
     ⟨⟨K*i+j.val,hj.1⟩,hj.2.1,fun bad => hi.2.2 ⟨j,hj.1,bad,hj.2.2⟩⟩⟩

theorem alternating_levels (room : m+2^q ≤ 2^(q+a)) :
    ∃ p : Program (Fin (m+m+q)), p.negs = a ∧ Checks p (Alternating.language (m+m)) :=
  have capacity : m+2^q ≤ 2^q*2^a := Nat.le_trans room (Nat.le_of_eq (powers _ _ _).symm)
  (reverse_labels (Nat.le_refl (2^q))).elim fun tags order =>
    (level_count a (band_levels (m+m) tags capacity)).elim fun p hp =>
      ⟨p,hp.1,fun x => (at_odd x).trans <|
        (bands_iff (Nat.pow_pos (Nat.zero_lt_succ _)) capacity order x).trans
          ⟨fun h => h.elim fun y hy => ⟨y,(hp.2 (x,y)).mp hy⟩,
           fun h => h.elim fun y hy => ⟨y,(hp.2 (x,y)).mpr hy⟩⟩⟩

end PNP.Pure.Arity

#print axioms PNP.Pure.Arity.quotient_exists
#print axioms PNP.Pure.Arity.decompose_slot
#print axioms PNP.Pure.Arity.bands_iff
#print axioms PNP.Pure.Arity.alternating_levels
