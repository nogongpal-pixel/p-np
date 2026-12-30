import PNP.PureHostileUnbounded

/-!
# One inversion suffices inside an existential test

Give each input and witness bit a second pin supplied by the witness.
A single inversion checks that no pair of pins is simultaneously true.
The remaining circuit is monotone, so any accepting consistent choice
can be enlarged to the full tuple of complementary pins.
-/

namespace PNP.Pure.Hostile

open Tape

variable {d : Nat} {W : Type}

def marks (a z : Word d) : Input (Fin d × Bool) :=
  fun i => if i.2 then a i.1 else z i.1

def conflict (l : List (Fin d)) (a : Input (Fin d × Bool)) :=
  Pure.any (fun i => a (i,true) && a (i,false)) l

theorem conflict_test : ∀ l : List (Fin d),
    Test (2*l.length) (fun a => conflict l a = true)
  | [] => .lit false
  | i::l =>
    (Test.either (conflict_test l) (gate_test .both (i,true) (i,false))).agree fun _ =>
      or_bit _ _

theorem present (a : Input (Fin d × Bool)) :
    conflict (positions d) a = true ↔
      ∃ i, a (i,true) = true ∧ a (i,false) = true :=
  (any_iff _ _).trans
    ⟨fun hit => hit.elim fun i hi => ⟨i, (and_bit _ _).mpr hi.2⟩,
     fun hit => hit.elim fun i hi => ⟨i, positions_all d i, (and_bit _ _).mp hi⟩⟩

theorem consistent (a : Word d) :
    ¬conflict (positions d) (bipolar a) = true :=
  fun hit => ((present _).mp hit).elim fun i hi =>
    (invert (a i)).mpr hi.2 hi.1

theorem enlarge {a z : Word d} (ok : ¬conflict (positions d) (marks a z) = true) :
    Sub (marks a z) (bipolar a) := fun
  | (_,true), h => h
  | (i,false), h => (invert (a i)).mp fun y =>
      ok ((present _).mpr ⟨i,y,h⟩)

def veto (p q : Program W) :=
  joint .both p (stitch q (.inv none (.output none)))

theorem veto_size (p q : Program W) :
    (veto p q).size = p.size+(1+q.size)+1 :=
  (joint_size _ _ _).trans (add_eq (add_eq rfl (stitch_size _ _)) rfl)

theorem veto_negs (p q : Program W) (hp : p.negs = 0) (hq : q.negs = 0) :
    (veto p q).negs = 1 :=
  have count : (stitch q (.inv none (.output none))).negs = 1 :=
    (stitch_negs _ _).trans (add_eq (Eq.refl 1) hq)
  (joint_negs _ _ _).trans (add_eq count hp)

theorem veto_spec (p q : Program W) (a : Input W) :
    output (veto p q) a = true ↔ output p a = true ∧ ¬output q a = true :=
  have flip : output (stitch q (.inv none (.output none))) a = !(output q a) :=
    stitch_eval _ _ _
  (bit_congr (joint_eval .both _ _ _)).trans <| (and_bit _ _).symm.trans
    ⟨fun h => ⟨h.1, (invert _).mpr (flip.symm.trans h.2)⟩,
     fun h => ⟨h.1, flip.trans ((invert _).mp h.2)⟩⟩

def paid (d s : Nat) := 2*s + (1+2*d) + 1

theorem guarded (p : Program (Fin d)) :
    ∃ r : Program (Fin d × Bool), r.size ≤ paid d p.size ∧ r.negs = 1 ∧
      ∀ a : Word d, output p a = true ↔ ∃ z : Word d, output r (marks a z) = true :=
  (simulate p (free d)).elim fun _ hg =>
    hg.1.elim fun _ ht =>
      ht.2.compile.elim fun pos hp =>
        (conflict_test (positions d)).compile.elim fun neg hn =>
          have left : pos.size ≤ 2*p.size := Nat.le_trans (Nat.le_of_eq hp.1) ht.1
          have right : neg.size = 2*d := hn.1.trans (congrArg (2*·) (positions_length d))
          have cost : (veto pos neg).size ≤ paid d p.size :=
            Nat.le_trans (Nat.le_of_eq (veto_size _ _)) <|
              Nat.succ_le_succ (Nat.add_le_add left (Nat.le_of_eq (add_eq rfl right)))
          ⟨veto pos neg, cost, veto_negs pos neg hp.2.1 hn.2.1, fun a =>
            ⟨fun yes =>
              ⟨fun i => !(a i), (veto_spec _ _ (bipolar a)).mpr
                ⟨(hp.2.2 _).mp ((hg.2 a).trans yes),
                 fun hit => consistent a ((hn.2.2 _).mpr hit)⟩⟩,
             fun yes => yes.elim fun z hz =>
               have split := (veto_spec pos neg (marks a z)).mp hz
               have ok : ¬conflict (positions d) (marks a z) = true :=
                 fun hit => split.2 ((hn.2.2 _).mp hit)
               (hg.2 a).symm.trans <| ht.2.increasing (enlarge ok)
                 ((hp.2.2 _).mpr split.1)⟩⟩

end PNP.Pure.Hostile

#print axioms PNP.Pure.Hostile.conflict_test
#print axioms PNP.Pure.Hostile.present
#print axioms PNP.Pure.Hostile.consistent
#print axioms PNP.Pure.Hostile.enlarge
#print axioms PNP.Pure.Hostile.veto_size
#print axioms PNP.Pure.Hostile.veto_negs
#print axioms PNP.Pure.Hostile.veto_spec
#print axioms PNP.Pure.Hostile.guarded
