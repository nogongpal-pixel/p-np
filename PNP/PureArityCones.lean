import PNP.PureArityCodes
import PNP.PureCones

/-!
# Certificate cones for the sharpness example

A cone above a concatenated word factors into independent conditions
on the input and the certificate. Using a reverse ordering of the
certificates, the union of the odd prefix cones minus the union of
the next even prefix cones has a simple existential projection.
-/

namespace PNP.Pure.Arity

open Tape Hostile Alternating

variable {n q m : Nat}

def starts (n : Nat) (label : Fin m → Word q) (t : Nat) :=
  (positions m).map fun i => append (prefixWord n (i.val+i.val+t)) (label i)

theorem starts_length (n : Nat) (label : Fin m → Word q) (t : Nat) :
    (starts n label t).length = m :=
  (mapped_length _ _).trans (positions_length _)

theorem in_cone (label : Fin m → Word q) (t : Nat) (x : Word n) (y : Word q) :
    Cone.positive (starts n label t) (append x y) = true ↔
      ∃ i : Fin m, Sub (prefixWord n (i.val+i.val+t)) x ∧ Sub (label i) y :=
  (Cone.positive_iff _ _).trans <|
    ⟨fun yes => yes.elim fun _ hu =>
      (map_back _ _ hu.1).elim fun i hi =>
        ⟨i, (sub_blocks _ _ _ _).mp (hi.2.symm ▸ hu.2)⟩,
     fun yes => yes.elim fun i hi =>
       ⟨_, mapped_mem _ (positions_all _ i), (sub_blocks _ _ _ _).mpr hi⟩⟩

def OddStop (m : Nat) (x : Word n) :=
  ∃ i : Fin m, Sub (prefixWord n (i.val+i.val+1)) x ∧
    ¬Sub (prefixWord n (i.val+i.val+2)) x

theorem cones_iff {label : Fin m → Word q}
    (order : ∀ i j, Sub (label i) (label j) → j.val ≤ i.val) (x : Word n) :
    OddStop m x ↔ ∃ y : Word q,
      Cone.positive (starts n label 1) (append x y) = true ∧
      ¬Cone.positive (starts n label 2) (append x y) = true :=
  ⟨fun yes => yes.elim fun i hi =>
    ⟨label i, (in_cone _ _ _ _).mpr ⟨i, hi.1, fun _ hit => hit⟩,
      fun no => ((in_cone _ _ _ _).mp no).elim fun j hj =>
        have le := order j i hj.2
        have bound := Nat.add_le_add_right (Nat.add_le_add le le) 2
        hi.2 (fun a hit => hj.1 a (prefix_order n bound a hit))⟩,
   fun yes => yes.elim fun _ h =>
    ((in_cone _ _ _ _).mp h.1).elim fun i hi =>
      ⟨i, hi.1, fun bad => h.2 ((in_cone _ _ _ _).mpr ⟨i,bad,hi.2⟩)⟩⟩

def outsideCone (p : Program (Fin n)) :=
  stitch p (.inv none (.output none))

theorem outside_eval (p : Program (Fin n)) (u : Word n) :
    output (outsideCone p) u = true ↔ ¬output p u = true :=
  have dual : ∀ b : Bool, (!b) = true ↔ ¬b = true := fun
    | true => ⟨fun h => (nomatch h), fun h => False.elim (h rfl)⟩
    | false => ⟨fun _ h => (nomatch h), fun _ => rfl⟩
  (bit_congr (stitch_eval _ _ _)).trans (dual _)

theorem outside_size (p : Program (Fin n)) :
    (outsideCone p).size = 1+p.size :=
  stitch_size _ _

theorem outside_cost (p : Program (Fin n)) (zero : p.negs = 0) :
    (outsideCone p).negs = 1 :=
  (stitch_negs _ _).trans (congrArg (1 + ·) zero)

def coneSize (n m q : Nat) :=
  Cone.budget (n+q) m + (1 + Cone.budget (n+q) m) + 1

theorem cone_program (n : Nat) (enough : m ≤ 2^q) :
    ∃ p : Program (Fin (n+q)), p.size = coneSize n m q ∧ p.negs = 1 ∧
      Checks p (fun x : Word n => OddStop m x) :=
  (reverse_labels enough).elim fun label order =>
  (Cone.positive_test (starts n label 1)).compile.elim fun pos hp =>
  (Cone.positive_test (starts n label 2)).compile.elim fun neg hn =>
    have sizeP := hp.1.trans (congrArg (Cone.budget (n+q)) (starts_length n label 1))
    have sizeN := hn.1.trans (congrArg (Cone.budget (n+q)) (starts_length n label 2))
    have cost := (outside_size neg).trans (congrArg (1 + ·) sizeN)
    have size := (joint_size .both pos (outsideCone neg)).trans
      (congrArg Nat.succ (add_eq sizeP cost))
    have count : (joint .both pos (outsideCone neg)).negs = 1 :=
      (joint_negs _ _ _).trans (add_eq (outside_cost neg hn.2.1) hp.2.1)
    have atWord : ∀ u,
        output (joint .both pos (outsideCone neg)) u = true ↔
          Cone.positive (starts n label 1) u = true ∧
          ¬Cone.positive (starts n label 2) u = true :=
      fun u => (bit_congr (joint_eval _ _ _ _)).trans <| (and_bit _ _).symm.trans <|
        ⟨fun h => ⟨(hp.2.2 u).mpr h.1,
          fun bad => (outside_eval neg u).mp h.2 ((hn.2.2 u).mp bad)⟩,
         fun h => ⟨(hp.2.2 u).mp h.1,
          (outside_eval neg u).mpr fun bad => h.2 ((hn.2.2 u).mpr bad)⟩⟩
    ⟨_, size, count, fun x => (cones_iff order x).trans
      ⟨fun h => h.elim fun y hy => ⟨y, (atWord _).mpr hy⟩,
       fun h => h.elim fun y hy => ⟨y, (atWord _).mp hy⟩⟩⟩

end PNP.Pure.Arity

#print axioms PNP.Pure.Arity.starts_length
#print axioms PNP.Pure.Arity.in_cone
#print axioms PNP.Pure.Arity.cones_iff
#print axioms PNP.Pure.Arity.outside_eval
#print axioms PNP.Pure.Arity.outside_size
#print axioms PNP.Pure.Arity.outside_cost
#print axioms PNP.Pure.Arity.cone_program
