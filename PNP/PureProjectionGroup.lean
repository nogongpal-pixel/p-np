import PNP.PureProjectionChain
import PNP.PureCatalogue

/-!
# Pack consecutive levels into ordered certificate blocks

A block reuses the same set of certificate labels as every other
block. The nested negative cones prevent different labels in the
block from rejecting the chosen positive point.
-/

namespace PNP.Pure.Arity.Projection

open Tape

variable {n K q b : Nat} {g : Word n → Bool} {f : Word n → Prop}
  {tags : Fin K → Word q}

def group (A : Nat → Batch (Fin n)) (tags : Fin K → Word q)
    (i : Nat) (z : Word n × Word q) :=
  ∃ j : Fin K, Up (A (K*i+j.val)) z.1 ∧ Sub (tags j) z.2

theorem group_positive (A : Nat → Batch (Fin n)) (tags : Fin K → Word q) (i : Nat) :
    Positive (paired n q) (group A tags i) := by
  let pin := fun (j : Fin K) (x : Word n) => append x (tags j)
  let batch := fun j : Fin K => (A (K*i+j.val)).map (pin j)
  let all := Catalogue.collect batch (positions K)
  obtain ⟨p,_,zero,spec⟩ := (Cone.positive_test all).compile
  refine ⟨p,zero,fun z => Iff.trans ?_ (spec (paired n q z))⟩
  apply Iff.trans _ (Cone.positive_iff _ _).symm
  constructor
  · intro hit
    obtain ⟨j,⟨x,mem,le⟩,label⟩ := hit
    exact ⟨pin j x,Catalogue.collect_mem batch (positions_all _ j) (mapped_mem _ mem),
      (sub_blocks _ _ _ _).mpr ⟨le,label⟩⟩
  · intro hit
    obtain ⟨u,mem,le⟩ := hit
    obtain ⟨j,_,got⟩ := Catalogue.collect_back batch mem
    obtain ⟨x,hx,eq⟩ := map_back (pin j) _ got
    have up : Sub (pin j x) (paired n q z) := eq.symm ▸ le
    have both := (sub_blocks _ _ _ _).mp up
    exact ⟨j,⟨x,hx,both.1⟩,both.2⟩

theorem group_levels (label : ∀ u, f u ↔ g u = true) (cap : Capacity f K b)
    (tags : Fin K → Word q) :
    Levels (paired n q) b (group (beginAt g) tags) (group (endAt g) tags) := by
  refine ⟨fun i _ => ⟨group_positive _ _ _,group_positive _ _ _⟩,?_,?_,?_⟩
  · intro i _ z hit
    exact hit.elim fun t ht => ⟨t,ends_before ht.1,ht.2⟩
  · intro i j lt _ z hit
    obtain ⟨t,pos,tag⟩ := hit
    have small : K*i+t.val < K*j+t.val := Nat.add_lt_add_right
      (Nat.mul_lt_mul_of_pos_left lt (Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt)) _
    exact ⟨t,cross small pos,tag⟩
  · intro i last z hit
    exact hit.elim fun j hj => empty_last label cap last j.val z.1 hj.1

theorem slot {t : Nat} (pos : 0 < K) (lt : t < K*b) :
    ∃ i, i < b ∧ ∃ j : Fin K, t = K*i+j.val := by
  obtain ⟨i,j,eq⟩ := quotient_exists pos t
  have low : i < b := Nat.lt_of_not_ge fun high =>
    Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left _ high)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq eq.symm))) lt
  exact ⟨i,low,j,eq⟩

theorem grouped_iff (stable : Stable g) (label : ∀ u, f u ↔ g u = true)
    (pos : 0 < K) (full : 0 < b) (cap : Capacity f K b)
    (order : ∀ i j, Sub (tags i) (tags j) → j.val ≤ i.val) (x : Word n) :
    f x ↔ ∃ y, Between b (group (beginAt g) tags) (group (endAt g) tags) (x,y) := by
  constructor
  · intro yes
    obtain ⟨t,lt,start,stop⟩ := first_level stable label pos full cap yes
    obtain ⟨i,low,j,eq⟩ := slot pos lt
    cases eq
    refine ⟨tags j,i,low,⟨j,start,fun _ h => h⟩,?_⟩
    intro miss
    obtain ⟨l,up,tag⟩ := miss
    exact stop (ends_down (Nat.add_le_add_left (order l j tag) _) up)
  · intro yes
    obtain ⟨y,i,_,⟨j,up,tag⟩,miss⟩ := yes
    exact (label x).mpr (between_yes stable up (fun bad => miss ⟨j,bad,tag⟩))

end PNP.Pure.Arity.Projection

#print axioms PNP.Pure.Arity.Projection.group_positive
#print axioms PNP.Pure.Arity.Projection.group_levels
#print axioms PNP.Pure.Arity.Projection.slot
#print axioms PNP.Pure.Arity.Projection.grouped_iff
