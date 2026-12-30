import PNP.PureLiftComputation
import PNP.PureWords
import PNP.PureWeights

/-!
# Bitwise monotonicity through the preparation phase

Legal labels form an antichain. Ordered labels either agree or the
lower label forces rejection or the higher one forces acceptance.
The untouched certificate may be held fixed.
-/

namespace PNP.Pure.Tape.Lift

def Below (x y : Tag) :=
  (x.1 = true → y.1 = true) ∧ (x.2.1 = true → y.2.1 = true) ∧
    (x.2.2 = true → y.2.2 = true)

set_option maxHeartbeats 700000 in
theorem antichain (x y : Tag) :
    Below x y → x = y ∨ (valid x = false ∧ high x = false) ∨
      (valid y = false ∧ high y = true) := by
  obtain ⟨a,b,c⟩ := x
  obtain ⟨d,e,f⟩ := y
  unfold Below
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem cascade {u v : Stream} {b c : Bool} (i k : Nat)
    (less : ∀ j, i ≤ j → j < i+k → Below (tag u (3*j)) (tag v (3*j)))
    (tail : (∀ j, i ≤ j → j < i+k → tag u (3*j) = tag v (3*j)) → b = c) :
    tagsFrom u b i k = true → tagsFrom v c i k = true := by
  induction k generalizing i with
  | zero =>
    have eq := tail fun j le hi => False.elim (Nat.not_le_of_lt hi le)
    exact fun yes => eq.symm.trans yes
  | succ k ih =>
    have front : i < i+(k+1) := Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)
    change (if valid (tag u (3*i)) then tagsFrom u b (i+1) k else high (tag u (3*i))) = true →
      (if valid (tag v (3*i)) then tagsFrom v c (i+1) k else high (tag v (3*i))) = true
    rcases antichain _ _ (less i (Nat.le_refl _) front) with same | stop | accept
    · have shift : i+1+k = i+(k+1) := Nat.succ_add _ _
      have more := ih (i+1) (fun j lo hi => less j (Nat.le_of_succ_le lo) (shift ▸ hi))
        (fun rest => tail fun j lo hi =>
          (Nat.lt_or_eq_of_le lo).elim (fun gt => rest j gt (shift.symm ▸ hi))
            (fun eq => by subst j; exact same))
      rw [same]
      by_cases ok : valid (tag v (3*i)) = true
      · rw [ite_eq_left ok, ite_eq_left ok]
        exact more
      · rw [ite_eq_right ok, ite_eq_right ok]
        exact id
    · rw [ite_eq_right (Bool.eq_false_iff.mp stop.1), stop.2]
      exact fun e => nomatch e
    · rw [ite_eq_right (Bool.eq_false_iff.mp accept.1)]
      exact fun _ => accept.2

variable {n m i j k d : Nat}

theorem in_word (x : Word n) (h : j < n) : stream x j = x ⟨j,h⟩ := dite_eq_left h

theorem stream_left (x : Word n) (y : Word m) (h : j < n) :
    stream (append x y) j = stream x j :=
  (in_word _ (Nat.lt_add_right m h)).trans <|
    (append_left x y ⟨j,h⟩).trans (in_word x h).symm

theorem stream_right (x : Word n) (y : Word m) (h : j < m) :
    stream (append x y) (n+j) = stream y j :=
  (in_word _ (Nat.add_lt_add_left h n)).trans <|
    (append_right x y j h).trans (in_word y h).symm

theorem full_tag (le : 3*k ≤ n) (lt : i < k) : 3*i+2 < n :=
  Nat.le_trans (Nat.mul_le_mul_left 3 lt) le

theorem tag_congr {u v : Stream} (a : u j = v j) (b : u (j+1) = v (j+1))
    (c : u (j+2) = v (j+2)) : tag u j = tag v j :=
  by unfold tag; rw [a,b,c]

theorem tag_left (x : Word n) (y : Word m) (h : j+2 < n) :
    tag (stream (append x y)) j = tag (stream x) j :=
  tag_congr (stream_left x y (Nat.le_of_succ_le (Nat.le_of_succ_le h)))
    (stream_left x y (Nat.le_of_succ_le h)) (stream_left x y h)

theorem stream_order {x z : Word n} (h : Sub x z) (lt : j < n)
    (bit : stream x j = true) : stream z j = true :=
  (in_word z lt).trans <| h _ ((in_word x lt).symm.trans bit)

theorem below_tag {x z : Word n} (y : Word m) (h : Sub x z) (lt : j+2 < n) :
    Below (tag (stream (append x y)) j) (tag (stream (append z y)) j) := by
  rw [tag_left _ _ lt, tag_left _ _ lt]
  exact ⟨stream_order h (Nat.le_of_succ_le (Nat.le_of_succ_le lt)),
    stream_order h (Nat.le_of_succ_le lt), stream_order h lt⟩

theorem in_cert (n j : Nat) (pos : 0 < j) (le : j ≤ n) :
    minus n j < n ∧ minus (n+n) j = n + minus n j := by
  obtain ⟨a, eq⟩ := difference le
  have sub : minus n j = a :=
    (congrArg (fun t => minus t j) eq).trans (minus_left _ _)
  have len : n+n = (n+a)+j :=
    (congrArg (n+·) (eq.trans (Nat.add_comm _ _))).trans (Nat.add_assoc _ _ _).symm
  rw [sub]
  exact ⟨Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_left pos) eq.symm,
    (congrArg (fun t => minus t j) len).trans (minus_right _ _)⟩

theorem cert_cell (x y : Word n) (h : 3*i+2 < n) :
    stream (append x y) (minus (n+n) (3*(i+1))) = stream y (minus n (3*(i+1))) :=
  have find := in_cert n (3*(i+1)) (Nat.zero_lt_succ _) h
  (congrArg (stream (append x y)) find.2).trans (stream_right x y find.1)

theorem double_len (eq : n = 3*k+d) : n+n = 6*k+(d+d) :=
  (add_eq eq eq).trans <| (Vote.sum_grid _ _ _ _).trans (add_eq (twice_three k) rfl)

theorem double_lt (h : d < 3) : d+d < 6 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_of_lt_succ h) (Nat.le_of_lt_succ h))
    (by decide)

variable {Q Γ : Type} (M : Machine Q Γ) {T : Nat → Nat} {V : Family}

theorem result_eq {x y : Word k} (h : Same x y) (t : Nat) :
    M.result x t = M.result y t := by
  obtain ⟨p, _, spec⟩ := M.compile k t
  exact (spec x).symm.trans ((program_respects p h).trans (spec y))

theorem fixed_tail (x z y : Word n) (le : 3*k ≤ n)
    (eq : ∀ i, i < k →
      tag (stream (append x y)) (3*i) = tag (stream (append z y)) (3*i)) :
    Same (takeWord (emitted (n+n) (stream (append x y))) k)
      (takeWord (emitted (n+n) (stream (append z y))) k) := by
  intro i
  have h := full_tag le i.isLt
  unfold takeWord emitted
  rw [eq i.val i.isLt, cert_cell x y h, cert_cell z y h]

theorem accepted_later (poly : Poly T) (decides : M.Decides T V) (x z y : Word n)
    (h : Sub x z) (yes : verifier M T (n+n) (append x y)) :
    verifier M T (n+n) (append z y) := by
  obtain ⟨k, d, lt, eq⟩ := chunks 2 n
  have le := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq eq.symm)
  have sem := fun w : Word n =>
    (semantics M poly decides (append w y) (double_len eq) (double_lt lt)).2
  apply (sem z).trans
  refine cascade 0 k ?_ ?_ ((sem x).symm.trans yes)
  · intro j _ hj
    exact below_tag y h (full_tag le (Nat.lt_of_lt_of_eq hj (Nat.zero_add _)))
  · intro agree
    have same := fixed_tail x z y le fun i hi =>
      agree i (Nat.zero_le _) (Nat.lt_of_lt_of_eq hi (Nat.zero_add _).symm)
    unfold finish
    rw [result_eq M same]

def raised (T : Nat → Nat) : Family :=
  fun n x => ∃ y : Word n, verifier M T (n+n) (append x y)

theorem increasing (poly : Poly T) (decides : M.Decides T V) (n : Nat) :
    Increasing (raised M T n) :=
  fun x z h yes => yes.elim fun y hy => ⟨y, accepted_later M poly decides x z y h hy⟩

theorem raised_np (poly : Poly T) (decides : M.Decides T V) :
    InNP (raised M T) :=
  ⟨_, _, verifier_time M poly decides, .variableN, fun _ _ => Iff.rfl⟩

end PNP.Pure.Tape.Lift

#print axioms PNP.Pure.Tape.Lift.antichain
#print axioms PNP.Pure.Tape.Lift.cascade
#print axioms PNP.Pure.Tape.Lift.cert_cell
#print axioms PNP.Pure.Tape.Lift.result_eq
#print axioms PNP.Pure.Tape.Lift.accepted_later
#print axioms PNP.Pure.Tape.Lift.increasing
#print axioms PNP.Pure.Tape.Lift.raised_np
