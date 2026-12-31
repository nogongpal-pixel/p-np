import PNP.PureProjectionGroup

/-!
# Inversion complexity with existential certificate pins

The descent bound is necessary and sufficient for every finite
pointwise Boolean label table. It controls inverters and supporting
witness pins. The total number of binary gates is unrestricted.
-/

namespace PNP.Pure.Arity.Projection

open Tape Hostile

variable {n q a r : Nat} {f : Word n → Prop}

def Limit (f : Word n → Prop) (r a : Nat) :=
  ∀ X k, Drops f X k → k+2^r ≤ 2^(r+a)

theorem realizes (lab : Labelled f) (respect : Respects f) (room : Limit f q a) :
    ∃ p : Program (Fin (n+q)), p.negs = a ∧ Checks p f := by
  obtain ⟨g,label⟩ := lab
  have stable : Stable g := fun u v same =>
    bool_agree ((label u).symm.trans ((respect u v same).trans (label v)))
  have cap : Capacity f (2^q) (2^a) := fun X k steps =>
    Nat.le_trans (room X k steps) (Nat.le_of_eq (powers _ _ _).symm)
  obtain ⟨tags,order⟩ := reverse_labels (Nat.le_refl (2^q))
  obtain ⟨p,negs,ok⟩ := level_count a (group_levels label cap tags)
  exact ⟨p,negs,fun x =>
    (grouped_iff stable label (Nat.pow_pos (Nat.zero_lt_succ 1))
      (Nat.pow_pos (Nat.zero_lt_succ 1)) cap order x).trans
    ⟨fun h => h.elim fun y hy => ⟨y,(ok (x,y)).mp hy⟩,
     fun h => h.elim fun y hy => ⟨y,(ok (x,y)).mpr hy⟩⟩⟩

theorem labels {p : Program (Fin (n+q))} (spec : Checks p f) : Labelled f :=
  ⟨fun x => Pure.any (fun y => output p (append x y)) (words q),fun x =>
    (spec x).trans <| Iff.trans
    ⟨fun h => h.elim fun y hy => (representatives y).elim fun z hz =>
      ⟨z,hz.1,(program_respects p (same_append (x := x) (x' := x)
        (fun _ => rfl) hz.2)).trans hy⟩,
     fun h => h.elim fun y hy => ⟨y,hy.2⟩⟩ (any_iff _ _).symm⟩

theorem width_iff :
    (∃ p : Program (Fin (n+q)), p.negs ≤ a ∧ Checks p f) ↔
      Labelled f ∧ Respects f ∧ Limit f q a :=
  ⟨fun h => h.elim fun _ hp =>
     ⟨labels hp.2,checks_respect hp.2,fun _ _ steps =>
       Nat.le_trans (width_limit hp.2 steps)
         (Nat.pow_le_pow_right (Nat.zero_lt_succ _) (Nat.add_le_add_left hp.1 q))⟩,
   fun h => (realizes h.1 h.2.1 h.2.2).elim fun p hp => ⟨p,Nat.le_of_eq hp.1,hp.2⟩⟩

def Bounded (f : Word n → Prop) (r a : Nat) :=
  ∃ q, ∃ p : Program (Fin (n+q)), ∃ Y : List (Fin q),
    p.negs ≤ a ∧ Checks p f ∧ WitnessSupport n q p Y ∧ Y.length ≤ r

theorem bounded_iff :
    Bounded f r a ↔ Labelled f ∧ Respects f ∧ Limit f r a := by
  constructor
  · intro h
    obtain ⟨q,p,Y,cost,spec,supp,le⟩ := h
    exact ⟨labels spec,checks_respect spec,fun _ _ steps =>
      Nat.le_trans (widen (support_bound spec supp steps) le)
        (Nat.pow_le_pow_right (Nat.zero_lt_succ _) (Nat.add_le_add_left cost r))⟩
  · intro h
    obtain ⟨p,cost,spec⟩ := width_iff.mpr h
    exact ⟨r,p,positions r,cost,spec,all_certificates _ _ _,Nat.le_of_eq (positions_length _)⟩

theorem np_iff {F : Family} (np : InNP F) (n r a : Nat) :
    Bounded (F n) r a ↔ Limit (F n) r a :=
  bounded_iff.trans ⟨fun h => h.2.2,
    fun limit => ⟨verifier_labels np n,np_respects np n,limit⟩⟩

theorem deterministic :
    (∃ p : Program (Fin n), p.negs ≤ a ∧ Solves p f) ↔
      Labelled f ∧ Respects f ∧ ∀ X k, Drops f X k → k < 2^a := by
  constructor
  · intro h
    obtain ⟨p,cost,spec⟩ := h
    exact ⟨⟨_,spec⟩,(checks_respect (q := 0) (p := p) (fun x =>
      (spec x).trans ⟨fun yes => ⟨fun _ => false,yes⟩,fun yes => yes.elim fun _ h => h⟩)),
      fun _ _ steps => Nat.lt_of_lt_of_le (ordinary_bound spec steps)
        (Nat.pow_le_pow_right (Nat.zero_lt_succ _) cost)⟩
  · intro h
    have limit : Limit f 0 a := fun X k steps =>
      Nat.le_trans (h.2.2 X k steps) (Nat.le_of_eq (congrArg (2^·) (Nat.zero_add _).symm))
    obtain ⟨p,cost,spec⟩ := width_iff.mpr ⟨h.1,h.2.1,limit⟩
    exact ⟨p,cost,fun x => (spec x).trans
      ⟨fun yes => yes.elim fun _ h => h,fun yes => ⟨fun _ => false,yes⟩⟩⟩

theorem worst_case (n r a : Nat) :
    (∀ f : Word n → Prop, Labelled f → Respects f → Bounded f r a) ↔
      ∀ k, k+k ≤ n+1 → k+2^r ≤ 2^(r+a) := by
  constructor
  · intro all k low
    have np := p_subset_np even_linear
    have limit := (np_iff np n r a).mp (all _ (verifier_labels np n) (np_respects np n))
    exact ((ceiling_exact n k).mpr low).elim fun x h => limit x k h
  · intro allow f lab resp
    exact bounded_iff.mpr ⟨lab,resp,fun _ k steps => allow k (ceiling resp steps)⟩

theorem worst_in_p (n r a : Nat) :
    Bounded (evenStart n) r a ↔
      ∀ f : Word n → Prop, Labelled f → Respects f → Bounded f r a := by
  have np := p_subset_np even_linear
  constructor
  · intro easy
    have limit := (np_iff np _ _ _).mp easy
    exact (worst_case n r a).mpr fun k low =>
      ((ceiling_exact n k).mpr low).elim fun x h => limit x k h
  · exact fun all => all _ (verifier_labels np n) (np_respects np n)

end PNP.Pure.Arity.Projection

#print axioms PNP.Pure.Arity.Projection.realizes
#print axioms PNP.Pure.Arity.Projection.labels
#print axioms PNP.Pure.Arity.Projection.width_iff
#print axioms PNP.Pure.Arity.Projection.bounded_iff
#print axioms PNP.Pure.Arity.Projection.np_iff
#print axioms PNP.Pure.Arity.Projection.deterministic
#print axioms PNP.Pure.Arity.Projection.worst_case
#print axioms PNP.Pure.Arity.Projection.worst_in_p
