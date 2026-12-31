import PNP.PurePeakGraph

/-!
# Earlier references in a bounded binary record

The reference block covers terminals and already completed gates.
Each new gate emits its two Boolean tags and two child records.
A later reference to that gate need only supply its address.
-/

namespace PNP.Pure.Tape.Peak.Count

open TraceBound Lift

variable {n m d k i j a b : Nat}

variable {x y t : Form} {pool seen rest : Bank} {u v w : List Bool}


def field : Nat → (Nat → Bool) → List Bool
  | 0, _ => []
  | k+1, f => f 0 :: field k (fun i => f (i+1))

def digits (d i : Nat) := field d (dig i)

theorem field_length (f : Nat → Bool) (k : Nat) : (field k f).length = k := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ (ih _)

theorem field_cancel {f g : Nat → Bool} (eq : field k f ++ u = field k g ++ v) :
    (∀ j, j < k → f j = g j) ∧ u = v := by
  induction k generalizing f g with
  | zero => exact ⟨fun _ lt => (Nat.not_lt_zero _ lt).elim,eq⟩
  | succ k ih =>
    have lead := List.cons.inj eq
    have pair := ih (f := fun i => f (i+1)) (g := fun i => g (i+1)) lead.2
    exact ⟨fun | 0,_ => lead.1 | i+1,h => pair.1 i (Nat.lt_of_succ_lt_succ h), pair.2⟩

theorem digits_cancel (l : i < 2^d) (r : j < 2^d)
    (eq : digits d i ++ u = digits d j ++ v) : i = j ∧ u = v := by
  obtain ⟨same,tail⟩ := field_cancel (k := d) (f := dig i) (g := dig j) eq
  have bits := (Binary.num_eq (k := d) (f := dig i) (g := dig j)).mpr same
  exact ⟨(Binary.value_dig d i l).symm.trans (bits.trans (Binary.value_dig d j r)),tail⟩

inductive At : Bank → Nat → Form → Prop
  | first {x xs} : At (x::xs) 0 x
  | next {x y xs i} : At xs i x → At (y::xs) (i+1) x

def lookup : Bank → Nat → Form
  | [],_ => .pin 0
  | a::_,0 => a
  | _::l,i+1 => lookup l i

theorem At.recover (c : At seen i x) : lookup seen i = x := by
  induction c with
  | first => rfl
  | next _ ih => exact ih

theorem At.unique (c : At seen i x) (e : At seen i y) : x = y :=
  c.recover.symm.trans e.recover

theorem locate (h : x ∈ seen) : ∃ i, i < seen.length ∧ At seen i x := by
  induction h with
  | head => exact ⟨0,Nat.zero_lt_succ _,.first⟩
  | tail _ _ ih =>
    obtain ⟨j,lt,r⟩ := ih
    exact ⟨j+1,Nat.succ_lt_succ lt,.next r⟩

inductive Named (n : Nat) (seen : Bank) : Nat → Form → Prop
  | direct {i : Nat} : i < n+2 → Named n seen i (.pin i)
  | old {j : Nat} {x : Form} : At seen j x → Named n seen (n+2+j) x

theorem left_cancel (e : a+i = a+j) : i = j := by
  induction a with
  | zero => exact (Nat.zero_add i).symm.trans (e.trans (Nat.zero_add j))
  | succ a ih => exact ih (Nat.succ.inj ((Nat.succ_add a i).symm.trans (e.trans (Nat.succ_add a j))))

theorem Named.unique (c : Named n seen i x) (e : Named n seen j y) (eq : i = j) :
    x = y := by
  cases c with
  | direct l =>
    cases e with
    | direct => exact congrArg Form.pin eq
    | old r => exact (Nat.not_lt_of_ge (Nat.le_add_right _ _) (eq ▸ l)).elim
  | old p =>
    cases e with
    | direct l => exact (Nat.not_lt_of_ge (Nat.le_add_right _ _) (eq.symm ▸ l)).elim
    | old r => exact p.unique ((left_cancel eq).symm ▸ r)

end PNP.Pure.Tape.Peak.Count

#print axioms PNP.Pure.Tape.Peak.Count.field_length
#print axioms PNP.Pure.Tape.Peak.Count.field_cancel
#print axioms PNP.Pure.Tape.Peak.Count.digits_cancel
#print axioms PNP.Pure.Tape.Peak.Count.At.recover
#print axioms PNP.Pure.Tape.Peak.Count.At.unique
#print axioms PNP.Pure.Tape.Peak.Count.locate
#print axioms PNP.Pure.Tape.Peak.Count.left_cancel
#print axioms PNP.Pure.Tape.Peak.Count.Named.unique
