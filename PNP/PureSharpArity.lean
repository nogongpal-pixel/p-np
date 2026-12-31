import PNP.PureSharpLedger
import PNP.PureArityShort

/-!
# Charging the two inputs of a binary gate

If one input is already present in the support of the continuation,
it needs at most one extra entry. Otherwise a sensitivity witness
transfers to the fresh wire. Only one operand with no bypass can
change between the two anchors and be sensitive at both.
-/

namespace PNP.Pure.Tape.TraceBound.Sharp

open Hostile

variable {W : Type} {p : Program W} {q : Program (Option W)}
  {f : Input W → Bool} {i j : W} {x y : Input W} {b : Ledger (Option W)}

def Valid (p : Program W) (x y : Input W) (a : Ledger W) :=
  Determines p a.support ∧ ∀ i, Twin p x y i → i ∈ a.extra

def Paid (p : Program W) (x y : Input W) :=
  ∃ a, Ledger.cost a + p.negs ≤ p.size+1 ∧ Valid p x y a

theorem passive (bind : Binds p q f) (ok : Valid q (extend x (f x)) (extend y (f y)) b)
    (quiet : none ∈ b.support → ∀ u v, f u = f v) : Valid p x y b.old := by
  constructor
  · intro u v equal
    exact (bind u).trans ((ok.1 _ _ (after_binding equal (fun live => quiet live u v))).trans
      (bind v).symm)
  · intro a hit
    exact retain _ _ (ok.2 _ (twin_old bind ok.1 (fun live u v _ => quiet live u v) hit))

def choose (x y : Input W) (i j : W) := if x i = y i then j else i

theorem key [DecidableEq W] (op : Bin)
    (formula : ∀ v, f v = combine op (v i) (v j))
    (bind : Binds p q f) (ok : Valid q (extend x (f x)) (extend y (f y)) b)
    {a : W} (target : a = i ∨ a = j) (cut : a ∉ b.old.support)
    (hit : Twin p x y a) : none ∈ b.extra ∧ choose x y i j = a := by
  cases target with
  | inl eq =>
    subst a
    have diff := gate_change op formula bind ok.1 cut hit
    exact ⟨ok.2 _ (twin_new bind ok.1 cut hit diff.1),ite_eq_right hit.1⟩
  | inr eq =>
    subst a
    have swap := fun v => (formula v).trans (symmetric op (v i) (v j))
    have diff := gate_change op swap bind ok.1 cut hit
    refine ⟨ok.2 _ (twin_new bind ok.1 cut hit diff.1),?_⟩
    cases diff.2 with
    | inl same =>
      subst i
      exact ite_eq_right hit.1
    | inr silent => exact ite_eq_left silent

theorem pay_gate [DecidableEq W] (op : Bin) (i j : W)
    (rest : Paid q (extend x (combine op (x i) (x j)))
      (extend y (combine op (y i) (y j)))) :
    Paid (.gate op i j q) x y := by
  let f := fun u : Input W => combine op (u i) (u j)
  have bind : Binds (.gate op i j q) q f := fun _ => rfl
  obtain ⟨a,budget,ok⟩ := rest
  cases Arity.either_mem none a.support with
  | inr missing =>
    have cost := Nat.le_trans (Nat.add_le_add_right a.old_cost _) budget
    exact ⟨a.old,Nat.le_succ_of_le cost,passive bind ok (fun live => (missing live).elim)⟩
  | inl live =>
    obtain ⟨c,price,old,left,right,first,last,slot⟩ := a.gate i j (choose x y i j) live
    have bound := Nat.add_le_add_right price q.negs
    rw [Nat.succ_add] at bound
    refine ⟨c,Nat.le_trans bound (Nat.succ_le_succ budget),
      Arity.gate_pins op ok.1 old.1 (fun _ => ⟨left,right⟩),?_⟩
    intro w twin
    if target : w = i ∨ w = j then
      cases Arity.either_mem w a.old.support with
      | inl inside =>
        cases target with
        | inl eq =>
          subst w
          exact first inside
        | inr eq =>
          subst w
          exact last inside
      | inr cut =>
        obtain ⟨extra,eq⟩ := key op (fun _ => rfl) bind ok target cut twin
        exact eq ▸ slot extra
    else
      have quiet : none ∈ a.support → ∀ u v, Only w u v → f u = f v := by
        intro _ u v agree
        change combine op (u i) (u j) = combine op (v i) (v j)
        exact congr (congrArg (combine op) (agree i (fun eq => target (.inl eq.symm))))
          (agree j (fun eq => target (.inr eq.symm)))
      exact old.2 _ (retain _ _ (ok.2 _ (twin_old bind ok.1 quiet twin)))

theorem pay_inv [DecidableEq W] (i : W)
    (rest : Paid q (extend x (!x i)) (extend y (!y i))) :
    Paid (.inv i q) x y := by
  let f := fun u : Input W => !u i
  have bind : Binds (.inv i q) q f := fun _ => rfl
  obtain ⟨a,budget,ok⟩ := rest
  cases Arity.either_mem none a.support with
  | inr missing =>
    have cost := Nat.le_trans (Nat.add_le_add_right a.old_cost _) budget
    exact ⟨a.old,Nat.succ_le_succ cost,passive bind ok (fun live => (missing live).elim)⟩
  | inl live =>
    obtain ⟨c,price,old,present,first,slot⟩ := a.invert i live
    have bound := Nat.le_trans (Nat.add_le_add_right price _) budget
    refine ⟨c,Nat.succ_le_succ bound,Arity.inv_pins ok.1 old.1 (fun _ => present),?_⟩
    intro w twin
    if eq : w = i then
      subst w
      cases Arity.either_mem i a.old.support with
      | inl inside => exact first inside
      | inr cut =>
        have diff : f x ≠ f y := fun ne => twin.1 (Bool.not_inj ne)
        exact slot (ok.2 _ (twin_new bind ok.1 cut twin diff))
    else
      have quiet : none ∈ a.support → ∀ u v, Only w u v → f u = f v :=
        fun _ _ _ agree => congrArg Bool.not (agree i (Ne.symm eq))
      exact old.2 _ (retain _ _ (ok.2 _ (twin_old bind ok.1 quiet twin)))

theorem pay_output (i : W) (eq : x i = y i) : Paid (.output i) x y := by
  refine ⟨⟨[i],[]⟩,Nat.le_refl _,fun _ _ h => h i (.head _),?_⟩
  intro j hit
  obtain ⟨z,only,diff⟩ := hit.2.1
  exact (diff (only i (fun h => hit.1 (h ▸ eq)))).elim

theorem pay_const (d : Bool) (rest : Paid q (extend x d) (extend y d)) :
    Paid (.const d q) x y := by
  obtain ⟨a,len,valid⟩ := rest
  have bind : Binds (.const d q) q (fun _ => d) := fun _ => rfl
  exact ⟨a.old,Nat.le_trans (Nat.add_le_add_right a.old_cost _) len,
    passive bind valid (fun _ _ _ => rfl)⟩

theorem two_anchor_bound [DecidableEq W] (p : Program W) :
    ∀ x y, output p x = output p y → Paid p x y :=
  Program.rec (motive := fun V r => DecidableEq V →
      ∀ x y, output r x = output r y → Paid r x y)
    (fun i _ _ _ eq => pay_output i eq)
    (fun d _ ih inst x y eq =>
      letI := inst
      pay_const d (ih inferInstance (extend x d) (extend y d) eq))
    (fun op i j _ ih inst x y eq =>
      letI := inst
      pay_gate op i j (ih inferInstance
        (extend x (combine op (x i) (x j))) (extend y (combine op (y i) (y j))) eq))
    (fun i _ ih inst x y eq =>
      letI := inst
      pay_inv i (ih inferInstance (extend x (!x i)) (extend y (!y i)) eq))
    p inferInstance

end PNP.Pure.Tape.TraceBound.Sharp

#print axioms PNP.Pure.Tape.TraceBound.Sharp.passive
#print axioms PNP.Pure.Tape.TraceBound.Sharp.key
#print axioms PNP.Pure.Tape.TraceBound.Sharp.pay_gate
#print axioms PNP.Pure.Tape.TraceBound.Sharp.pay_inv
#print axioms PNP.Pure.Tape.TraceBound.Sharp.pay_output
#print axioms PNP.Pure.Tape.TraceBound.Sharp.pay_const
#print axioms PNP.Pure.Tape.TraceBound.Sharp.two_anchor_bound
