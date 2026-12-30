import PNP.PureArityFold

/-!
# Grouping odd stops for the sharpness result

Use blocks of K odd positions, with the same certificate labels in
each block. Only positions below the length cutoff m are retained.
The predicates for odd and even prefixes give the ordered levels.
-/

namespace PNP.Pure.Arity

open Tape Alternating

variable {n q K m b i j : Nat} {label : Fin K → Word q}

theorem filtered {W : Type} (keep : W → Bool) (a : W) :
    ∀ l : List W, a ∈ l.filter keep ↔ a ∈ l ∧ keep a = true
  | [] => ⟨fun h => (nomatch h), fun h => nomatch h.1⟩
  | j::l =>
    if hit : keep j = true then
      have eq : (j::l).filter keep = j::l.filter keep := List.filter_cons_of_pos hit
      ⟨fun mem =>
        match (show a ∈ j::l.filter keep from eq ▸ mem) with
        | .head _ => ⟨.head _,hit⟩
        | .tail _ h =>
          have old := (filtered keep a l).mp h
          ⟨.tail _ old.1, old.2⟩,
       fun h =>
         have mem : a ∈ j::l.filter keep :=
           match h.1 with
           | .head _ => .head _
           | .tail _ old => .tail _ ((filtered keep a l).mpr ⟨old,h.2⟩)
         eq.symm ▸ mem⟩
    else
      have eq : (j::l).filter keep = l.filter keep := List.filter_cons_of_neg hit
      ⟨fun mem =>
        have old := (filtered keep a l).mp (eq ▸ mem)
        ⟨.tail _ old.1,old.2⟩,
       fun h =>
         have old : a ∈ l := match h.1 with
           | .head _ => False.elim (hit h.2)
           | .tail _ mem => mem
         eq.symm ▸ (filtered keep a l).mpr ⟨old,h.2⟩⟩

def paired (n q : Nat) (z : Word n × Word q) := append z.1 z.2

def point (K i j t : Nat) := K*i+j+(K*i+j)+t

def band (n m : Nat) (label : Fin K → Word q) (t i : Nat) (z : Word n × Word q) :=
  ∃ j : Fin K, K*i+j.val < m ∧
    Sub (prefixWord n (point K i j.val t)) z.1 ∧ Sub (label j) z.2

theorem band_positive (n m : Nat) (label : Fin K → Word q) (t i : Nat) :
    Positive (paired n q) (band n m label t i) :=
  let keep := fun j : Fin K => decide (K*i+j.val < m)
  let l := (positions K).filter keep
  let mark := fun j : Fin K => append (prefixWord n (point K i j.val t)) (label j)
  have retained : ∀ j : Fin K, j ∈ l ↔ K*i+j.val < m :=
    fun j => (filtered keep j _).trans
      ⟨fun h => (truth _).mp h.2, fun h => ⟨positions_all _ _,(truth _).mpr h⟩⟩
  (Cone.positive_test (l.map mark)).compile.elim fun p hp =>
    ⟨p,hp.2.1,fun z =>
      have meaning : Cone.positive (l.map mark) (paired n q z) = true ↔
          band n m label t i z :=
        (Cone.positive_iff _ _).trans
          ⟨fun yes => yes.elim fun _ hu =>
            (map_back _ _ hu.1).elim fun j hj =>
              have up : Sub (mark j) (paired n q z) := hj.2.symm ▸ hu.2
              ⟨j,(retained _).mp hj.1,(sub_blocks _ _ _ _).mp up⟩,
           fun yes => yes.elim fun _ hj =>
             ⟨_,mapped_mem mark ((retained _).mpr hj.1),(sub_blocks _ _ _ _).mpr hj.2⟩⟩
      meaning.symm.trans (hp.2.2 _)⟩

theorem band_order (lt : i < j) (z : Word n × Word q) (yes : band n m label 1 j z) :
    band n m label 2 i z :=
  yes.elim fun t ht =>
    have earlier : K*i+t.val < K*j+t.val := Nat.add_lt_add_right
      (Nat.mul_lt_mul_of_pos_left lt (Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt)) _
    have bound : point K i t.val 2 ≤ point K j t.val 1 :=
      have hi := Nat.add_le_add earlier earlier
      have first : point K i t.val 2 ≤ K*j+t.val+(K*j+t.val) :=
        Nat.le_trans (Nat.le_of_eq (twice_step _).symm) hi
      Nat.le_succ_of_le first
    ⟨t, Nat.lt_trans earlier ht.1, fun a h => ht.2.1 a (prefix_order n bound a h), ht.2.2⟩

theorem band_levels (n : Nat) (label : Fin K → Word q) (room : m+K ≤ K*b) :
    Levels (paired n q) b (band n m label 1) (band n m label 2) :=
  ⟨fun i _ => ⟨band_positive _ _ _ _ i,band_positive _ _ _ _ i⟩,
   fun _ _ _ yes => yes.elim fun j hj =>
     ⟨j,hj.1,fun a h => hj.2.1 a (prefix_order n (Nat.le_succ _) a h),hj.2.2⟩,
   fun _ _ lt _ => band_order lt,
   fun i last _ yes => yes.elim fun _ hj =>
     have bound : m+K ≤ K*i+K :=
       Nat.le_trans room (Nat.le_of_eq (congrArg (K * ·) last.symm))
     Nat.not_lt_of_ge (Nat.le_trans (drop_suffix bound) (Nat.le_add_right _ _)) hj.1⟩

end PNP.Pure.Arity

#print axioms PNP.Pure.Arity.filtered
#print axioms PNP.Pure.Arity.band_positive
#print axioms PNP.Pure.Arity.band_order
#print axioms PNP.Pure.Arity.band_levels
