import PNP.PureGate
import PNP.PureBinaryDigits
import PNP.PureCompiler

/-!
# A common bound for all binary truth tables

The serial program uses a full decision tree. Each internal node
introduces one inversion, two conjunctions and a disjunction.
-/

namespace PNP.Pure.Tape.Peak

open TraceBound Universal Lift

variable {N n m s t i j k a b : Nat}


def choose (p q : Program (Fin n)) : Program (Fin (n+1)) :=
  let head : Fin (n+1) := ⟨0,Nat.zero_lt_succ n⟩
  joint .either
    (joint .both (reindex p Fin.succ) (.inv head (.output none)))
    (joint .both (reindex q Fin.succ) (.output head))

theorem choose_cost (p q : Program (Fin n)) :
    (choose p q).size = (p.size+1+1)+(q.size+0+1)+1 := by
  unfold choose
  rw [joint_size,joint_size,joint_size,reindex_size,reindex_size]
  rfl

theorem choose_eval (p q : Program (Fin n)) (x : Word (n+1)) :
    output (choose p q) x =
      if x ⟨0,Nat.zero_lt_succ n⟩ then output q (fun i => x i.succ)
      else output p (fun i => x i.succ) := by
  unfold choose
  rw [joint_eval,joint_eval,joint_eval,
    reindex_eval p Fin.succ (fun i => x i.succ) x (fun _ => rfl),
    reindex_eval q Fin.succ (fun i => x i.succ) x (fun _ => rfl)]
  let h : Fin (n+1) := ⟨0,Nat.zero_lt_succ n⟩
  change (output p (fun i => x i.succ) && !x h ||
    output q (fun i => x i.succ) && x h) = if x h then _ else _
  cases output p (fun i => x i.succ) <;> cases output q (fun i => x i.succ) <;>
    cases x h <;> rfl

theorem choose_four (p q : Program (Fin n)) :
    (choose p q).size + 4 = (p.size + 4) + (q.size + 4) := by
  rw [choose_cost]
  have step (u v : Nat) :
      (u+1+1)+(v+0+1)+1+4 = (u+4)+(v+4) := by
    rw [Nat.add_assoc (u+1+1) (v+0+1) 1, Nat.add_assoc (u+1+1) _ 4,
      Nat.add_assoc (v+0+1) 1 4]
    change u+2+(v+6) = u+4+(v+4)
    rw [Nat.add_assoc u 2, Nat.add_assoc u 4,
        Nat.add_left_comm 2 v, Nat.add_left_comm 4 v]
  exact step _ _

theorem table_bound (n : Nat) (f : Nat → Bool) :
    ∃ p : Program (Fin n), p.size+4 = 4*2^n ∧ ∀ x : Word n, output p x = f (value x) := by
  induction n generalizing f with
  | zero => exact ⟨.const (f 0) (.output none),rfl,fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨p,hp,ep⟩ := ih (fun i => f (TraceBound.push i false))
    obtain ⟨q,hq,eq⟩ := ih (fun i => f (TraceBound.push i true))
    refine ⟨choose p q,?_,fun x => ?_⟩
    · rw [choose_four,hp,hq,Nat.pow_succ,Nat.mul_two,Nat.mul_add]
    · rw [choose_eval,ep,eq]
      change _ = f (TraceBound.push (value (fun i : Fin n => x i.succ)) (x ⟨0,Nat.zero_lt_succ n⟩))
      cases x ⟨0,Nat.zero_lt_succ n⟩ <;> rfl

end PNP.Pure.Tape.Peak

#print axioms PNP.Pure.Tape.Peak.choose_cost
#print axioms PNP.Pure.Tape.Peak.choose_eval
#print axioms PNP.Pure.Tape.Peak.choose_four
#print axioms PNP.Pure.Tape.Peak.table_bound
