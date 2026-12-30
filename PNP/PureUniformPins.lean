import PNP.PureUniform

/-!
# Free constants and finite descriptions

The number of constant bindings in raw syntax is unbounded even at
zero size. Each program nevertheless has an equivalent representative
with just two constant bindings. This does not assert the existence
of circuits selecting witnesses or of a uniform machine evaluating
their descriptions.
-/

namespace PNP.Pure.Tape.Uniform.Pins

variable {W : Type}

def binds {W : Type} : Program W → Nat
  | .output _ => 0
  | .const _ p | .gate _ _ _ p | .inv _ p => binds p + 1

def Moved (p : Program W) :=
  ∀ {V : Type} (r : W → V) (c : Bool → V), ∃ q : Program V,
    q.size = p.size ∧ q.negs = p.negs ∧ binds q = p.size ∧
    ∀ (x : Input W) (y : Input V), (∀ i, y (r i) = x i) →
      (∀ b, y (c b) = b) → output q y = output p x

theorem move (p : Program W) : Moved p :=
  Program.rec (motive := fun _ a => Moved a)
    (fun {_} i {_} r _ => ⟨.output (r i),rfl,rfl,rfl,fun _ _ pins _ => pins i⟩)
    (fun {_} b _ ih {_} r c =>
      (ih (fun | none => c b | some i => r i) c).elim fun q e =>
        ⟨q,e.1,e.2.1,e.2.2.1,fun x y pins lit =>
          e.2.2.2 (extend x b) y (fun | none => lit b | some i => pins i) lit⟩)
    (fun {_} op i j _ ih {_} r c =>
      (ih (Option.map r) (fun b => some (c b))).elim fun q e =>
        ⟨.gate op (r i) (r j) q,congrArg Nat.succ e.1,e.2.1,
          congrArg Nat.succ e.2.2.1,fun x y pins lit =>
            e.2.2.2 (extend x (combine op (x i) (x j)))
              (extend y (combine op (y (r i)) (y (r j))))
              (fun | none => congr (congrArg (combine op) (pins i)) (pins j)
                   | some k => pins k) lit⟩)
    (fun {_} i _ ih {_} r c =>
      (ih (Option.map r) (fun b => some (c b))).elim fun q e =>
        ⟨.inv (r i) q,congrArg Nat.succ e.1,congrArg Nat.succ e.2.1,
          congrArg Nat.succ e.2.2.1,fun x y pins lit =>
            e.2.2.2 (extend x (!x i)) (extend y (!y (r i)))
              (fun | none => congrArg Bool.not (pins i) | some j => pins j) lit⟩) p

theorem normalized (p : Program W) :
    ∃ q : Program W, q.size = p.size ∧ q.negs = p.negs ∧
      binds q = p.size + 2 ∧ ∀ x, output q x = output p x :=
  (move p (fun i => some (some i)) (fun | false => some none | true => none)).elim
    fun q e => ⟨.const false (.const true q),e.1,e.2.1,congrArg (fun i => i+2) e.2.2.1,
      fun x => e.2.2.2 x (extend (extend x false) true)
        (fun _ => rfl) (fun | false | true => rfl)⟩

theorem many_free (k : Nat) :
    ∀ U : Type, ∃ p : Program U, p.size = 0 ∧ binds p = k+1 ∧
      ∀ x, output p x = true :=
  Nat.rec (motive := fun j => ∀ U : Type, ∃ p : Program U, p.size = 0 ∧ binds p = j+1 ∧
    ∀ x, output p x = true)
    (fun _ => ⟨.const true (.output none),rfl,rfl,fun _ => rfl⟩)
    (fun _ ih U => (ih (Option U)).elim fun q h =>
      ⟨.const false q,h.1,congrArg Nat.succ h.2.1,fun x => h.2.2 (extend x false)⟩) k

def Bounded (F : Family) :=
  ∃ S, Poly S ∧ ∀ n, ∃ p : Program (Fin n), p.size ≤ S n ∧
    binds p = p.size+2 ∧ Solves p (F n)

theorem bounded_iff {F : Family} : Bounded F ↔ Small F :=
  ⟨fun w => w.elim fun s h => ⟨s,h.1,fun n =>
      (h.2 n).elim fun p hp => ⟨p,hp.1,hp.2.2⟩⟩,
   fun w => w.elim fun s h => ⟨s,h.1,fun n =>
     (h.2 n).elim fun p hp => (normalized p).elim fun q eq =>
       ⟨q,Nat.le_trans (Nat.le_of_eq eq.1) hp.1,
        eq.2.2.1.trans (congrArg (fun i => i+2) eq.1.symm),
        fun x => (hp.2 x).trans (bit_congr (eq.2.2.2 x).symm)⟩⟩⟩

end PNP.Pure.Tape.Uniform.Pins

#print axioms PNP.Pure.Tape.Uniform.Pins.move
#print axioms PNP.Pure.Tape.Uniform.Pins.normalized
#print axioms PNP.Pure.Tape.Uniform.Pins.many_free
#print axioms PNP.Pure.Tape.Uniform.Pins.bounded_iff
