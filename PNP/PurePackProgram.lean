import PNP.PurePackWire

/-!
# Exact cost of substituting the packed word into a shared program

Each member of the pending list gets one inverter. The resulting
negative pin is reused for every occurrence of that input. The two
constant bindings are counted separately from the charged gates.
-/

namespace PNP.Pure.Tape.Universal.PackCost

open PNP.Pure.Tape.Uniform.Pins

variable {n : Nat} {V : Type}

def install (neg : Fin n → V) (i j : Fin n) : Option V :=
  if j = i then none else some (neg j)

theorem installed {x : Word n} {y : Input V} {pos neg : Fin n → V}
    {i : Fin n} {pending : List (Fin n)}
    (raw : ∀ j, y (pos j) = x j)
    (haveNeg : ∀ j, j ∉ i::pending → y (neg j) = !x j) :
    ∀ j, j ∉ pending → extend y (!y (pos i)) (install neg i j) = !x j := by
  intro j outside
  unfold install
  if eq : j = i then
    subst j
    rw [ite_eq_left rfl]
    exact congrArg Bool.not (raw i)
  else
    rw [ite_eq_right eq]
    exact haveNeg j fun mem => match mem with
      | .head _ => eq rfl
      | .tail _ rest => outside rest

theorem allocate (R : Nat) (d : Index.Description) (n m : Nat)
    (p : Program (Fin (packLength R n m))) (pending : List (Fin n))
    {V : Type} (pos neg : Fin n → V) (lit : Bool → V) :
    ∃ q : Program V,
      q.size = p.size + pending.length ∧ q.negs = p.negs + pending.length ∧
      binds q = p.size + pending.length ∧
      ∀ (x : Word n) (y : Input V),
        (∀ j, y (pos j) = x j) →
        (∀ j, j ∉ pending → y (neg j) = !x j) →
        (∀ b, y (lit b) = b) →
        output q y = output p (pack R d x m) := by
  induction pending generalizing V with
  | nil =>
    obtain ⟨q,size,invs,labels,eval⟩ := move p
      (fun i => wire R d pos neg lit i.val) lit
    exact ⟨q,size,invs,labels,fun x y raw inv bits => eval (pack R d x m) y
      (wire_value R d m raw (fun j => inv j (fun bad => nomatch bad)) bits) bits⟩
  | cons i pending ih =>
    obtain ⟨q,size,invs,labels,eval⟩ :=
      ih (fun j => some (pos j)) (install neg i) (fun b => some (lit b))
    exact ⟨.inv (pos i) q,congrArg Nat.succ size,congrArg Nat.succ invs,
      congrArg Nat.succ labels,fun x y raw inv bits =>
        eval x (extend y (!y (pos i))) raw (installed raw inv) bits⟩

theorem project (R : Nat) (d : Index.Description) (n m : Nat)
    (p : Program (Fin (packLength R n m))) :
    ∃ q : Program (Fin n), q.size = p.size + n ∧ q.negs = p.negs + n ∧
      binds q = p.size + n + 2 ∧ ∀ x : Word n, output q x = output p (pack R d x m) := by
  let pos := fun i : Fin n => some (some i)
  let lit : Bool → Option (Option (Fin n)) := fun b => if b then none else some none
  obtain ⟨q,size,invs,labels,eval⟩ := allocate R d n m p (positions n) pos pos lit
  have count := positions_length n
  exact ⟨.const false (.const true q),size.trans (congrArg (p.size + ·) count),
    invs.trans (congrArg (p.negs + ·) count),
    congrArg (fun k => k+2) (labels.trans (congrArg (p.size + ·) count)),
    fun x => eval x (extend (extend x false) true) (fun _ => rfl)
      (fun j missing => (missing (positions_all n j)).elim) (fun | false | true => rfl)⟩

theorem transfer (R : Nat) (d : Index.Description) (n m : Nat)
    {f : Word (packLength R n m) → Prop} {p : Program (Fin (packLength R n m))}
    (solves : Solves p f) :
    ∃ q : Program (Fin n), q.size = p.size + n ∧ q.negs = p.negs + n ∧
      binds q = p.size + n + 2 ∧ Solves q (fun x => f (pack R d x m)) := by
  obtain ⟨q,size,invs,labels,eval⟩ := project R d n m p
  exact ⟨q,size,invs,labels,fun x => (solves _).trans (bit_congr (eval x).symm)⟩


end PNP.Pure.Tape.Universal.PackCost

#print axioms PNP.Pure.Tape.Universal.PackCost.installed
#print axioms PNP.Pure.Tape.Universal.PackCost.allocate
#print axioms PNP.Pure.Tape.Universal.PackCost.project
#print axioms PNP.Pure.Tape.Universal.PackCost.transfer
