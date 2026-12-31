import PNP.PureCursorCheck

/-!
# Elementary commands on bounded positions

All equality claims about stores are pointwise. The bounds in these
lemmas refer to the cost of the concrete Cursor instructions.
-/

namespace PNP.Pure.Tape.Cursor.Counter

variable {n t k i j a : Nat} {x : Word n} {s u v e : Store} {c l r : Cmd} {b f : Bool}

def Within (n : Nat) (s : Store) := ∀ i, s i ≤ n

theorem Within.write_at (h : Within n s) (i : Nat) (ha : a ≤ n) : Within n (write s i a) :=
  fun j =>
    match Nat.decEq j i with
    | isTrue eq =>
      Nat.le_trans (Nat.le_of_eq ((congrArg (write s i a) eq).trans (write_self s i a))) ha
    | isFalse ne => Nat.le_trans (Nat.le_of_eq (write_ne s i a j ne)) (h j)

theorem restore (m : Match n k e s) (h : Within n u) (p : ∀ j, j < k → u j = s j) :
    Match n k e u :=
  ⟨h, fun j hj => (p j hj).trans (m.same j hj)⟩

def literal (b : Bool) : Cmd := .test 0 (fun _ _ => b)

def zero (i : Nat) : Cmd := .test i (fun z _ => z)

def chain (c l : Cmd) : Cmd := .branch c l l

theorem say (x : Word n) (b : Bool) (s : Store) : Takes x (literal b) s s b 1 :=
  ⟨1,Nat.le_refl 1,.test 0 (fun _ _ => b) s⟩

theorem test_zero (x : Word n) (s : Store) (i : Nat) : Takes x (zero i) s s (s i == 0) 1 :=
  ⟨1,Nat.le_refl 1,.test i (fun z _ => z) s⟩

theorem zero_true (x : Word n) (h : s i = 0) : Takes x (zero i) s s true 1 :=
  Eq.subst (motive := fun z => Takes x (zero i) s s (z == 0) 1) h (test_zero x s i)

theorem zero_false (x : Word n) (h : 0 < s i) : Takes x (zero i) s s false 1 := by
  have a := test_zero x s i
  exact Eq.subst (motive := fun z => Takes x (zero i) s s (z == 0) 1)
    (Nat.succ_pred_eq_of_pos h).symm a

theorem if_true (hc : Takes x c s u true t) (r : Cmd) (hl : Takes x l u v b a) :
    Takes x (.branch c l r) s v b (t+a+1) :=
  Takes.branch hc hl

theorem if_false (hc : Takes x c s u false t) (l : Cmd) (hr : Takes x r u v b a) :
    Takes x (.branch c l r) s v b (t+a+1) :=
  Takes.branch hc hr

theorem then_do (hc : Takes x c s u b t) (hl : Takes x l u v f a) :
    Takes x (chain c l) s v f (t+a+1) := by
  cases b
  · exact if_false hc l hl
  · exact if_true hc l hl

def down (s : Store) (i : Nat) := write s i (s i).pred

def up (s : Store) (i : Nat) := write s i (s i+1)

theorem dec (x : Word n) (s : Store) (i : Nat) : Takes x (.move i .left) s (down s i) true 1 :=
  ⟨1,Nat.le_refl 1,.move i .left s⟩

theorem inc (x : Word n) (h : s i < n) : Takes x (.move i .right) s (up s i) true 1 := by
  have eq : Heads.shift n (s i) .right = s i+1 := ite_eq_left h
  have h' : Takes x (.move i .right) s (write s i (Heads.shift n (s i) .right)) true 1 :=
    ⟨1,Nat.le_refl 1,.move i .right s⟩
  exact Eq.subst (motive := fun z => Takes x (.move i .right) s (write s i z) true 1) eq h'

theorem down_self (s : Store) (i : Nat) : down s i i = (s i).pred := write_self s i _

theorem up_self (s : Store) (i : Nat) : up s i i = s i+1 := write_self s i _

theorem down_ne (s : Store) (h : j ≠ i) : down s i j = s j := write_ne s i _ j h

theorem up_ne (s : Store) (h : j ≠ i) : up s i j = s j := write_ne s i _ j h

theorem Within.down_at (h : Within n s) (i : Nat) : Within n (down s i) :=
  h.write_at i (Nat.le_trans (Nat.pred_le (s i)) (h i))

theorem Within.up_at (h : Within n s) (p : s i < n) : Within n (up s i) :=
  h.write_at i p

end PNP.Pure.Tape.Cursor.Counter

#print axioms PNP.Pure.Tape.Cursor.Counter.Within.write_at
#print axioms PNP.Pure.Tape.Cursor.Counter.restore
#print axioms PNP.Pure.Tape.Cursor.Counter.say
#print axioms PNP.Pure.Tape.Cursor.Counter.test_zero
#print axioms PNP.Pure.Tape.Cursor.Counter.zero_true
#print axioms PNP.Pure.Tape.Cursor.Counter.zero_false
#print axioms PNP.Pure.Tape.Cursor.Counter.if_true
#print axioms PNP.Pure.Tape.Cursor.Counter.if_false
#print axioms PNP.Pure.Tape.Cursor.Counter.then_do
#print axioms PNP.Pure.Tape.Cursor.Counter.dec
#print axioms PNP.Pure.Tape.Cursor.Counter.inc
#print axioms PNP.Pure.Tape.Cursor.Counter.down_self
#print axioms PNP.Pure.Tape.Cursor.Counter.up_self
#print axioms PNP.Pure.Tape.Cursor.Counter.down_ne
#print axioms PNP.Pure.Tape.Cursor.Counter.up_ne
#print axioms PNP.Pure.Tape.Cursor.Counter.Within.down_at
#print axioms PNP.Pure.Tape.Cursor.Counter.Within.up_at
