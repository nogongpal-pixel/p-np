import PNP.PureHostileProjection
import PNP.PureBalanceWitnesses

/-!
# The effect of increasingness on projected witnesses

An increasing dependence on the witness collapses the existential test
at the all-ones witness, at no extra gate cost. If every pin is treated
monotonically, the resulting deterministic circuit can also be chosen
with zero inversions.
-/

namespace PNP.Pure.Hostile

open Tape

variable {n q : Nat} {f : Word n → Prop} {p : Program (Fin (n+q))}

def Ordered (n q : Nat) (p : Program (Fin (n+q))) :=
  ∀ (x : Word n) (y z : Word q), Sub y z →
    output p (append x y) = true → output p (append x z) = true

def ones (q : Nat) : Word q := fun _ => true

theorem fixed_top (order : Ordered n q p) (spec : Checks p f) (x : Word n) :
    f x ↔ output p (append x (ones q)) = true :=
  (spec x).trans
    ⟨fun yes => yes.elim fun y hy => order x y (ones q) (fun _ _ => rfl) hy,
     fun hit => ⟨ones q,hit⟩⟩

theorem ordered_collapse (order : Ordered n q p) (spec : Checks p f) :
    ∃ r : Program (Fin n), r.size ≤ p.size ∧ Solves r f :=
  (Available.substitute p (Balance.fixed_pins n (ones q))).elim fun r hr =>
    ⟨r, hr.1, fun x => (fixed_top order spec x).trans (bit_congr (hr.2 x).symm)⟩

theorem extend_order (x : Word n) {y z : Word q} (h : Sub y z) :
    Sub (append x y) (append x z) :=
  fun i hit => (Nat.lt_or_ge i.val n).elim
    (fun lt => (append_left x z ⟨i.val,lt⟩).trans
      ((append_left x y ⟨i.val,lt⟩).symm.trans hit))
    (fun ge => (difference ge).elim fun j eq =>
      have lt : j < q := Nat.lt_of_add_lt_add_left
        (Nat.lt_of_le_of_lt (Nat.le_of_eq eq.symm) i.isLt)
      have idx : i = ⟨n+j,Nat.add_lt_add_left lt n⟩ := Fin.ext eq
      (congrArg (append x z) idx).trans <| (append_right x z j lt).trans <|
        h ⟨j,lt⟩ ((append_right x y j lt).symm.trans
          ((congrArg (append x y) idx.symm).trans hit)))

theorem increasing_program {W : Type} (r : Program W) (mono : r.negs = 0) :
    Fits r.size (output r) :=
  (Test.exact_model _ _).mpr ⟨r, Nat.le_refl _, mono, fun _ => rfl⟩

theorem zero_ordered (mono : p.negs = 0) : Ordered n q p :=
  (increasing_program p mono).elim fun _ fit =>
    fun x _ _ h => fit.2.increasing (extend_order x h)

theorem top_free (i : Fin (n+q)) :
    Test 0 (fun x : Word n => append x (ones q) i = true) :=
  (Nat.lt_or_ge i.val n).elim
    (fun lt => (Test.pin ⟨i.val,lt⟩).agree fun x => bit_congr (append_left x _ _).symm)
    (fun ge => (difference ge).elim fun j eq =>
      have lt : j < q := Nat.lt_of_add_lt_add_left
        (Nat.lt_of_le_of_lt (Nat.le_of_eq eq.symm) i.isLt)
      have idx : i = ⟨n+j,Nat.add_lt_add_left lt n⟩ := Fin.ext eq
      (Test.lit true).agree fun x => bit_congr <|
        ((congrArg (append x (ones q)) idx).trans (append_right _ _ j lt)).symm)

theorem no_inversions (mono : p.negs = 0) (spec : Checks p f) :
    ∃ r : Program (Fin n), r.size ≤ p.size ∧ r.negs = 0 ∧ Solves r f :=
  (increasing_program p mono).elim fun _ fit =>
    (fit.2.rewire (fun x => append x (ones q)) (top_free (n := n) (q := q))).compile.elim
      fun r hr =>
        ⟨r, Nat.le_trans (Nat.le_of_eq hr.1) fit.1, hr.2.1, fun x =>
          (fixed_top (zero_ordered mono) spec x).trans (hr.2.2 x)⟩

variable {F : Family}

def OrderedProjection (F : Family) :=
  ∃ S, Poly S ∧ ∀ n, ∃ q, ∃ p : Program (Fin (n+q)),
    p.size ≤ S n ∧ Ordered n q p ∧ Checks p (F n)

def ZeroProjection (F : Family) :=
  ∃ S, Poly S ∧ ∀ n, ∃ q, ∃ p : Program (Fin (n+q)),
    p.size ≤ S n ∧ p.negs = 0 ∧ Checks p (F n)

def MonotoneSize (F : Family) :=
  ∃ S, Poly S ∧ ∀ n, ∃ p : Program (Fin n), p.size ≤ S n ∧ p.negs = 0 ∧ Solves p (F n)

theorem ordered_iff : OrderedProjection F ↔ Small F :=
  ⟨fun h => h.elim fun S hs =>
     ⟨S, hs.1, fun n => (hs.2 n).elim fun _ witness => witness.elim fun _ hp =>
       (ordered_collapse hp.2.1 hp.2.2).elim fun r hr =>
         ⟨r, Nat.le_trans hr.1 hp.1, hr.2⟩⟩,
   fun h => h.elim fun S hs =>
     ⟨S, hs.1, fun n => (hs.2 n).elim fun p hp =>
       ⟨0, p, hp.1, fun _ _ _ _ hit => hit, no_witness hp.2⟩⟩⟩

theorem zero_iff : ZeroProjection F ↔ MonotoneSize F :=
  ⟨fun h => h.elim fun S hs =>
     ⟨S, hs.1, fun n => (hs.2 n).elim fun _ witness => witness.elim fun _ hp =>
       (no_inversions hp.2.1 hp.2.2).elim fun r hr =>
         ⟨r, Nat.le_trans hr.1 hp.1, hr.2⟩⟩,
   fun h => h.elim fun S hs =>
     ⟨S, hs.1, fun n => (hs.2 n).elim fun p hp =>
       ⟨0, p, hp.1, hp.2.1, no_witness hp.2.2⟩⟩⟩

theorem zero_requires_increasing (h : ZeroProjection F) (n : Nat) :
    Increasing (F n) :=
  (zero_iff.mp h).elim fun _ hs =>
    (hs.2 n).elim fun p hp =>
      (increasing_program p hp.2.1).elim fun _ fit =>
        fun x y le yes => (hp.2.2 y).mpr (fit.2.increasing le ((hp.2.2 x).mp yes))

end PNP.Pure.Hostile

#print axioms PNP.Pure.Hostile.fixed_top
#print axioms PNP.Pure.Hostile.ordered_collapse
#print axioms PNP.Pure.Hostile.extend_order
#print axioms PNP.Pure.Hostile.increasing_program
#print axioms PNP.Pure.Hostile.zero_ordered
#print axioms PNP.Pure.Hostile.top_free
#print axioms PNP.Pure.Hostile.no_inversions
#print axioms PNP.Pure.Hostile.ordered_iff
#print axioms PNP.Pure.Hostile.zero_iff
#print axioms PNP.Pure.Hostile.zero_requires_increasing
