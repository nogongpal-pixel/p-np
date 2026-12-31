import PNP.PureSharpHistory

/-!
# Linear bounds for comparisons on a bounded family of address fields

Digits of a field are literals or input pins. Comparing two fields of
width w uses at most six gates per bit. The inductive carry is passed
only once to avoid duplicating its cost.
-/

namespace PNP.Pure.Tape.TraceBound.Sharp

variable {X W : Type} {e : X → Input W}
  {u v : X → Nat} {w s : Nat} {c : X → Bool}

def Digits (e : X → Input W) (u : X → Nat) (w : Nat) :=
  (∀ x, u x < 2^w) ∧ ∀ k, Run e (fun x => dig (u x) k) 0

def carry (a b c : Bool) := ((!a) && b) || (((!a) || b) && c)

def testOrder (i j : Nat) (c : Bool) :=
  if i < j then true else if j < i then false else c

theorem carry_left (i j : Nat) (c : Bool) (lt : i < j) :
    testOrder i j c = true := ite_eq_left lt

theorem carry_right (i j : Nat) (c : Bool) (lt : j < i) :
    testOrder i j c = false :=
  (ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt lt))).trans (ite_eq_left lt)

theorem carry_same (i : Nat) (c : Bool) : testOrder i i c = c :=
  (ite_eq_right (Nat.lt_irrefl _)).trans (ite_eq_right (Nat.lt_irrefl _))

theorem carry_step (i j : Nat) (a b c : Bool) :
    testOrder (push i a) (push j b) c = testOrder i j (carry a b c) := by
  cases Nat.lt_or_ge i j with
  | inl lt =>
    have h := Nat.lt_of_lt_of_le (push_lt lt a)
      (Nat.le_add_right _ (if b then 1 else 0))
    exact (carry_left _ _ _ h).trans (carry_left _ _ _ lt).symm
  | inr ge =>
    cases Nat.lt_or_eq_of_le ge with
    | inl gt =>
      have h := Nat.lt_of_lt_of_le (push_lt gt b)
        (Nat.le_add_right _ (if a then 1 else 0))
      exact (carry_right _ _ _ h).trans (carry_right _ _ _ gt).symm
    | inr eq =>
      subst j
      rw [carry_same]
      cases a <;> cases b
      · exact carry_same _ _
      · exact carry_left _ _ _ (Nat.lt_succ_self _)
      · exact carry_right _ _ _ (Nat.lt_succ_self _)
      · exact carry_same _ _

theorem test_step (i j : Nat) (c : Bool) :
    testOrder i j c = testOrder (Scan.half i) (Scan.half j) (carry (dig i 0) (dig j 0) c) := by
  obtain ⟨k,a,rfl⟩ := split_digit i
  obtain ⟨l,b,rfl⟩ := split_digit j
  rw [Scan.half_push,Scan.half_push,dig_push_zero,dig_push_zero]
  exact carry_step _ _ _ _ _

theorem Digits.tail (h : Digits e u (w+1)) :
    Digits e (fun x => Scan.half (u x)) w := by
  refine ⟨fun x => ?_,fun k => h.2 (k+1)⟩
  have room := h.1 x
  obtain ⟨i,b,eq⟩ := split_digit (u x)
  rw [eq] at room
  dsimp only
  rw [eq,Scan.half_push]
  exact half_lt room

theorem carry_run {a b : X → Bool} (A : Run e a 0) (B : Run e b 0) (C : Run e c s) :
    Run e (fun x => carry (a x) (b x) (c x)) (6+s) := by
  have h := Run.gate .either (Run.gate .both A.negate B)
    (Run.gate .both (Run.gate .either A.negate B) C)
  have eq : 2+(2+s+1)+1 = 6+s := by
    rw [Nat.add_comm 2 (2+s+1),Nat.add_comm 2 s,Nat.add_comm 6 s]
  exact eq ▸ h

theorem test_run (a : Digits e u w) (b : Digits e v w) (d : Run e c s) :
    Run e (fun x => testOrder (u x) (v x) (c x)) (6*w+s) := by
  induction w generalizing u v c s with
  | zero =>
    rw [Nat.mul_zero,Nat.zero_add]
    apply d.agree
    intro x
    have lu := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (a.1 x))
    have lv := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (b.1 x))
    rw [lu,lv,carry_same]
  | succ w ih =>
    have next := ih a.tail b.tail (carry_run (a.2 0) (b.2 0) d)
    rw [Nat.mul_succ,Nat.add_assoc]
    exact next.agree fun x => (test_step _ _ _).symm

theorem test_false (i j : Nat) : testOrder i j false = decide (i < j) := by
  if lt : i < j then
    exact (carry_left _ _ _ lt).trans (decide_eq_true lt).symm
  else
    cases Nat.lt_or_eq_of_le (Nat.le_of_not_lt lt) with
    | inl gt => exact (carry_right _ _ _ gt).trans (decide_eq_false lt).symm
    | inr eq =>
      subst j
      exact (carry_same _ _).trans (decide_eq_false lt).symm

theorem Digits.less (a : Digits e u w) (b : Digits e v w) :
    Run e (fun x => decide (u x < v x)) (6*w) :=
  (test_run a b (Run.lit (k := 0) _ false)).agree fun _ => test_false _ _

theorem compare_same (i j : Nat) :
    ((!decide (i < j)) && (!decide (j < i))) = (i == j) := by
  if h : i = j then
    subst j
    rw [decide_eq_false (Nat.lt_irrefl i),Universal.TableauProof.same_number i]
    rfl
  else
    have neq : (i == j) = false := Bool.eq_false_iff.mpr fun e => h (Universal.TableauProof.number.mp e)
    rw [neq]
    cases Nat.lt_or_ge i j with
    | inl lt =>
      rw [decide_eq_true lt]
      rfl
    | inr ge =>
      rw [decide_eq_true (Nat.lt_of_le_of_ne ge (Ne.symm h))]
      cases decide (i < j) <;> rfl

theorem Digits.equal (a : Digits e u w) (b : Digits e v w) :
    Run e (fun x => u x == v x) ((6*w+1)+(6*w+1)+1) :=
  (Run.gate .both (a.less b).negate (b.less a).negate).agree fun _ => compare_same _ _

end PNP.Pure.Tape.TraceBound.Sharp

#print axioms PNP.Pure.Tape.TraceBound.Sharp.carry_left
#print axioms PNP.Pure.Tape.TraceBound.Sharp.carry_right
#print axioms PNP.Pure.Tape.TraceBound.Sharp.carry_same
#print axioms PNP.Pure.Tape.TraceBound.Sharp.carry_step
#print axioms PNP.Pure.Tape.TraceBound.Sharp.test_step
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Digits.tail
#print axioms PNP.Pure.Tape.TraceBound.Sharp.carry_run
#print axioms PNP.Pure.Tape.TraceBound.Sharp.test_run
#print axioms PNP.Pure.Tape.TraceBound.Sharp.test_false
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Digits.less
#print axioms PNP.Pure.Tape.TraceBound.Sharp.compare_same
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Digits.equal
