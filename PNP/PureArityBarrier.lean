import PNP.PureArityCeiling

/-!
# Maximum descent counts already occur in P

Complementing the answer of the linear-clock prefix machine gives a
full-arity language that realizes every admissible descent count at
every length. Any proposed separation criterion preserved when more
descent counts are attained therefore fails on this language if it
holds for any NP language. This does not address criteria that also
use the positions of the changes or the structure of the verifier.
-/

namespace PNP.Pure.Arity

open Tape Alternating

variable {n k : Nat}

def reversed : Machine State Letter :=
  { machine with accept := fun q => !q.2 }

def evenStart : Family :=
  fun n x => reversed.result x (n+1) = true

theorem same_run (x : Word n) : ∀ t, reversed.after x t = machine.after x t
  | 0 => rfl
  | t+1 => congrArg machine.step (same_run x t)

theorem even_linear : InP evenStart :=
  ⟨_,_,reversed,_,Poly.variableN.add (.constant 1),fun _ x =>
    ⟨(congrArg (fun c : Config State Letter => machine.halted c.state)
       (same_run x _)).trans (halt x),Iff.rfl⟩⟩

theorem on_prefix (len : k ≤ n) :
    reversed.result (prefixWord n k) (n+1) = !(toggle k) :=
  (congrArg (fun c : Config State Letter => reversed.accept c.state)
    (same_run (prefixWord n k) _)).trans
    (congrArg Bool.not (Alternating.parity len))

theorem even_full (n : Nat) : FullArity (evenStart n) :=
  fun i =>
    ⟨prefixWord n i.val,prefixWord n (i.val+1),single_flip i,fun same =>
      changes (!(toggle i.val)) <|
        (on_prefix (Nat.le_of_lt i.isLt)).symm.trans <|
          (bool_agree same).trans (on_prefix i.isLt)⟩

def early (n i : Nat) := prefixWord n (i+i).pred

theorem maximum (room : k+k ≤ n+1) : Drops (evenStart n) (early n) k :=
  fun i hi =>
    have cut : i+i+1 ≤ n :=
      Nat.le_of_succ_le_succ <| Nat.le_trans (Nat.le_of_eq (twice_step i).symm)
        (Nat.le_trans (Nat.add_le_add hi hi) room)
    have endAt : early n (i+1) = prefixWord n (i+i+1) :=
      congrArg (fun t : Nat => prefixWord n t.pred) (twice_step i)
    have lower : evenStart n (prefixWord n (i+i)) :=
      (on_prefix (Nat.le_of_succ_le cut)).trans (congrArg Bool.not (even i))
    have upper : ¬evenStart n (prefixWord n (i+i+1)) :=
      fun hit => Bool.noConfusion
        (hit.symm.trans ((on_prefix cut).trans (congrArg (fun b => !(!b)) (even i))))
    ⟨prefixWord n (i+i), prefix_order n (Nat.pred_le _),
      endAt.symm ▸ prefix_order n (Nat.le_succ (i+i)), lower, endAt.symm ▸ upper⟩

theorem ceiling_exact (n k : Nat) :
    (∃ x, Drops (evenStart n) x k) ↔ k+k ≤ n+1 :=
  ⟨fun yes => yes.elim fun _ steps => np_ceiling (p_subset_np even_linear) steps,
   fun room => ⟨early n,maximum room⟩⟩

def Dominates (G F : Family) :=
  (∀ n, FullArity (F n) → FullArity (G n)) ∧
  ∀ n k x, Drops (F n) x k → ∃ y, Drops (G n) y k

theorem dominates_np {F : Family} (np : InNP F) : Dominates evenStart F :=
  ⟨fun n _ => even_full n,fun _ _ _ steps => ⟨_,maximum (np_ceiling np steps)⟩⟩

def Upward (C : Family → Prop) :=
  ∀ F G, Dominates G F → C F → C G

theorem profile_exact {C : Family → Prop} (upward : Upward C) :
    (∃ F, InNP F ∧ C F) ↔ C evenStart :=
  ⟨fun yes => yes.elim fun _ h => upward _ _ (dominates_np h.1) h.2,
   fun h => ⟨_,p_subset_np even_linear,h⟩⟩

theorem profile_barrier :
    ¬∃ C : Family → Prop, Upward C ∧ (∃ F, InNP F ∧ C F) ∧
      ∀ G, InNP G → C G → ¬InP G :=
  fun yes => yes.elim fun _ h =>
    h.2.2 evenStart (p_subset_np even_linear) ((profile_exact h.1).mp h.2.1) even_linear

end PNP.Pure.Arity

#print axioms PNP.Pure.Arity.same_run
#print axioms PNP.Pure.Arity.even_linear
#print axioms PNP.Pure.Arity.on_prefix
#print axioms PNP.Pure.Arity.even_full
#print axioms PNP.Pure.Arity.maximum
#print axioms PNP.Pure.Arity.ceiling_exact
#print axioms PNP.Pure.Arity.dominates_np
#print axioms PNP.Pure.Arity.profile_exact
#print axioms PNP.Pure.Arity.profile_barrier
