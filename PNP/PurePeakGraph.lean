import PNP.PurePeak
import PNP.PureCrossCountWords

/-!
# Naming only earlier operations and input bits

Every circuit determines a tree over two-input Boolean operations.
The tree may repeat subtrees. All its internal subtrees lie in a
single list of length equal to the charged gate count.
-/

namespace PNP.Pure.Tape.Peak.Count

open TraceBound Lift

variable {n m d k i j a b : Nat}

variable {W : Type}


inductive Form where
  | pin : Nat → Form
  | gate : Bool → Bool → Form → Form → Form
  deriving DecidableEq

abbrev Bank := List Form

def readPin (x : Word n) : Nat → Bool
  | 0 => false
  | 1 => true
  | i+2 => stream x i

def run (x : Word n) : Form → Bool
  | .pin i => readPin x i
  | .gate g o a b => Gate.logic g o (run x a) (run x b)

def height : Form → Nat
  | .pin _ => 0
  | .gate _ _ a b => height a + height b + 1

def Valid (n : Nat) (pool : Bank) : Form → Prop
  | .pin i => i < n+2
  | .gate g o a b => Form.gate g o a b ∈ pool ∧ Valid n pool a ∧ Valid n pool b

variable {f g : Form} {pool : Bank}

theorem Valid.extend (h : Valid n pool f) (g : Form) : Valid n (g::pool) f := by
  induction f with
  | pin i => exact h
  | gate _ _ _ _ l r => exact ⟨.tail _ h.1,l h.2.1,r h.2.2⟩

def ref (f : Form) (views : W → Form) : Option W → Form
  | none => f
  | some i => views i

def literal : Bool → Form
  | false => .pin 0
  | true => .pin 1

theorem literal_valid (b : Bool) : Valid n pool (literal b) := by
  cases b
  · exact Nat.zero_lt_succ _
  · exact Nat.succ_lt_succ (Nat.zero_lt_succ _)

theorem literal_eval (x : Word n) (b : Bool) : run x (literal b) = b := by
  cases b <;> rfl

def Compiles (n : Nat) (pool : Bank) (views : W → Form) (p : Program W) :=
  ∃ (out : Bank) (f : Form), out.length = pool.length+p.size ∧ Valid n out f ∧
    ∀ (x : Word n) (y : Input W), (∀ i, run x (views i) = y i) → run x f = output p y

theorem gate_valid (g o : Bool) (u : W → Form) (ok : ∀ i, Valid n pool (u i)) (a b : W) :
    ∀ i, Valid n (Form.gate g o (u a) (u b)::pool)
      (ref (Form.gate g o (u a) (u b)) u i)
  | none => ⟨.head _,(ok a).extend _,(ok b).extend _⟩
  | some i => (ok i).extend _

theorem compile (p : Program W) (u : W → Form) (ok : ∀ i, Valid n pool (u i)) :
    Compiles n pool u p := by
  induction p generalizing pool with
  | output i => exact ⟨pool,u i,rfl,ok i,fun _ _ h => h i⟩
  | const b p ih =>
    obtain ⟨out,v,sz,fits,read⟩ := ih (ref (literal b) u) (pool := pool)
      (fun | none => literal_valid b | some i => ok i)
    exact ⟨out,v,sz,fits,fun x y h => read x (extend y b)
      (fun | none => literal_eval _ _ | some i => h i)⟩
  | inv i p ih =>
    obtain ⟨out,v,sz,fits,read⟩ := ih _ (gate_valid false false u ok i i)
    refine ⟨out,v,sz.trans (Nat.succ_add _ _),fits,?_⟩
    intro x y h
    exact read x (extend y (!y i))
      (fun | none => congrArg Bool.not (h i) | some j => h j)
  | gate op i j p ih =>
    obtain ⟨out,v,sz,fits,read⟩ := ih _ (gate_valid true (Gate.kind op) u ok i j)
    refine ⟨out,v,sz.trans (Nat.succ_add _ _),fits,?_⟩
    intro x y h
    apply read x (extend y (combine op (y i) (y j)))
    intro a
    cases a with
    | none => exact (Gate.kind_eval op _ _).trans (congr (congrArg (combine op) (h i)) (h j))
    | some k => exact h k

theorem graph (p : Program (Fin n)) :
    ∃ (pool : Bank) (f : Form), pool.length = p.size ∧ Valid n pool f ∧
      ∀ x : Word n, run x f = output p x := by
  let u := fun i : Fin n => Form.pin (i.val+2)
  obtain ⟨pool,f,sz,valid,ok⟩ := compile (pool := []) (n := n) p u
    (fun i => Nat.add_lt_add_right i.isLt 2)
  exact ⟨pool,f,sz.trans (Nat.zero_add _),valid,fun x => ok x x
    (fun i => in_word x i.isLt)⟩

end PNP.Pure.Tape.Peak.Count

#print axioms PNP.Pure.Tape.Peak.Count.Valid.extend
#print axioms PNP.Pure.Tape.Peak.Count.literal_valid
#print axioms PNP.Pure.Tape.Peak.Count.literal_eval
#print axioms PNP.Pure.Tape.Peak.Count.gate_valid
#print axioms PNP.Pure.Tape.Peak.Count.compile
#print axioms PNP.Pure.Tape.Peak.Count.graph
