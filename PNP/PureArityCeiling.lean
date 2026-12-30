import PNP.PureArityExact

/-!
# A ceiling on what the number of descents can witness

Along a rising chain every change of answer strictly increases Hamming
weight. The first descent may start at weight zero. Later descents
must each be preceded by a rise. The proof only requires the language
to respect pointwise equality, a property established here for NP.
-/

namespace PNP.Pure.Arity

open Tape Hostile Cycle

variable {n q k : Nat} {f : Word n → Prop} {F : Family} {x : Nat → Word n}

def Respects (f : Word n → Prop) :=
  ∀ u v : Word n, Same u v → (f u ↔ f v)

theorem checks_respect {p : Program (Fin (n+q))} (spec : Checks p f) :
    Respects f :=
  fun u v eq =>
    have same : ∀ y : Word q, output p (append u y) = output p (append v y) :=
      fun _ => program_respects p (same_append eq (fun _ => rfl))
    (spec u).trans <| Iff.trans
      ⟨fun yes => yes.elim fun y hy => ⟨y,(same y).symm.trans hy⟩,
       fun yes => yes.elim fun y hy => ⟨y,(same y).trans hy⟩⟩ (spec v).symm

theorem np_respects (h : InNP F) (n : Nat) : Respects (F n) :=
  h.elim fun _ hv => hv.elim fun width hw =>
    (p_subset_small hw.1).elim fun _ small =>
      (small.2 (n+width n)).elim fun p hp =>
        have spec : Checks p (F n) :=
          fun u => (hw.2.2 n u).trans
            ⟨fun yes => yes.elim fun y hy => ⟨y,(hp.2 _).mp hy⟩,
             fun yes => yes.elim fun y hy => ⟨y,(hp.2 _).mpr hy⟩⟩
        checks_respect spec

theorem count_below {u v : Word n} (up : Sub u v) :
    ∀ l : List (Fin n), count u l ≤ count v l
  | [] => Nat.le_refl _
  | i::l => Nat.add_le_add (count_below up l) (bit_le _ _ (up i))

theorem change_cost (respect : Respects f) {u v : Word n} (up : Sub u v)
    (diff : ¬(f u ↔ f v)) : wt u < wt v :=
  Nat.lt_of_le_of_ne (count_below up _) fun tie =>
    diff (respect u v (Balance.aligned tie rfl up))

theorem weight_needed (respect : Respects f) (x : Nat → Word n) :
    ∀ k, Drops f x k → k+k ≤ wt (x k)+1 ∧ (k = 0 ∨ ¬f (x k))
  | 0, _ => ⟨Nat.zero_le _, .inl rfl⟩
  | k+1, steps =>
    have prev := weight_needed respect x k (fun i hi => steps i (Nat.lt_succ_of_lt hi))
    (steps k (Nat.lt_succ_self _)).elim fun z hz =>
      have first : k+k ≤ wt z :=
        prev.2.elim (fun eq => eq.symm ▸ Nat.zero_le _) fun no =>
          Nat.le_trans prev.1
            (change_cost respect hz.1 (fun iff => no (iff.mpr hz.2.2.1)))
      have second := change_cost respect hz.2.1 (fun iff => hz.2.2.2 (iff.mp hz.2.2.1))
      ⟨Nat.le_trans (Nat.le_of_eq (twice_step k)) <|
        Nat.succ_le_succ (Nat.lt_of_le_of_lt first second), .inr hz.2.2.2⟩

theorem ceiling (respect : Respects f) (steps : Drops f x k) : k+k ≤ n+1 :=
  have cap : wt (x k) ≤ n :=
    Nat.le_trans (count_cap _ _) (Nat.le_of_eq (positions_length _))
  Nat.le_trans (weight_needed respect x k steps).1 (Nat.succ_le_succ cap)

theorem np_ceiling (np : InNP F) (steps : Drops (F n) x k) : k+k ≤ n+1 :=
  ceiling (np_respects np n) steps

end PNP.Pure.Arity

#print axioms PNP.Pure.Arity.checks_respect
#print axioms PNP.Pure.Arity.np_respects
#print axioms PNP.Pure.Arity.count_below
#print axioms PNP.Pure.Arity.change_cost
#print axioms PNP.Pure.Arity.weight_needed
#print axioms PNP.Pure.Arity.ceiling
#print axioms PNP.Pure.Arity.np_ceiling
