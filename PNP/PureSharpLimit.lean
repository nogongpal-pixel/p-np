import PNP.PureSharpExpand

/-!
# Matching order of the logarithmic remainder

For every n at least five, the lower and upper bounds have the
same linear coefficient two. After subtracting 2n, both are of order
log n for this fixed machine. The upper bound even uses one circuit
simultaneously for all words of each length with the required header.
-/

namespace PNP.Pure.Tape.TraceBound.Sharp.Scan

open Universal Window.Loose

variable {n k : Nat}

def ceiling (n : Nat) := n+n+517*(width n+3)+2

theorem early (big : 5 ≤ n) : (n+n)*2 < 2^n := by
  induction big with
  | refl => decide
  | @step m hm ih =>
    have four : 4 ≤ 2^m := Nat.le_trans (by decide : 4 ≤ 2^5)
      (Nat.pow_le_pow_right (Nat.zero_lt_succ _) hm)
    rw [Nat.succ_add,Nat.succ_mul]
    change (m+m+1)*2 + 2 < 2^(m+1)
    rw [Nat.succ_mul,next_power]
    exact Nat.add_lt_add_of_lt_of_le (c := 4) ih four

theorem narrow (big : 5 ≤ n) : width n + 2 ≤ n := by
  have pos := Nat.le_trans (by decide : 1 ≤ 5) big
  have low := Nat.mul_le_mul_right 2 (range_width pos).1
  have lt : 2^(width n+1) < 2^n := Nat.lt_of_le_of_lt low (early big)
  exact Nat.lt_of_not_ge fun high =>
    Nat.not_le_of_lt lt (Nat.pow_le_pow_right (Nat.zero_lt_succ _) high)

theorem enough (big : 5 ≤ n) : Room 5 n (width n+2) ((n+n)*2+1) := by
  have pos := Nat.le_trans (by decide : 1 ≤ 5) big
  have hi := (range_width pos).2
  rw [next_power,← Nat.mul_two n,← Nat.mul_two (2^(width n))] at hi
  have lt : n < 2^(width n) := Nat.lt_of_not_ge fun ge =>
    Nat.not_le_of_lt hi (Nat.mul_le_mul_right 2 ge)
  have upper : n+n+2 ≤ 2^(width n+1) := by
    rw [next_power]
    have both := Nat.add_le_add lt lt
    rw [Nat.succ_add] at both
    exact both
  have last : (n+n)*2+1 < top (width n+2) := by
    have room := Nat.mul_le_mul_right 2 upper
    rw [Nat.succ_mul,Nat.succ_mul] at room
    exact top_iff.mpr (Nat.le_of_succ_le room)
  have len := Nat.le_trans (Nat.le_add_right (n+n) (n+n))
    (Nat.le_trans (Nat.le_of_eq (Nat.mul_two _).symm)
      (Nat.le_of_succ_le (Nat.le_of_lt last)))
  exact ⟨Nat.le_trans big (Nat.le_trans (Nat.le_add_right _ _) len),len,last⟩

theorem accounting (eq : width n+2+k = n) :
    519*(width n+2+1)+(k+k) = ceiling n := by
  have one : width n+3+k = n+1 := (Nat.succ_add _ _).trans (congrArg Nat.succ eq)
  unfold ceiling
  rw [Nat.succ_mul 518,Nat.succ_mul 517,Nat.add_assoc (517*_),
    Nat.add_assoc (517*_),Nat.add_add_add_comm (width n+3) (width n+3) k k,one,
    Nat.succ_add n (n+1),Nat.add_comm (n+n) (517*_)]
  rfl

theorem shared_upper (big : 5 ≤ n) :
    ∃ p : Program (Pin n), p.size ≤ ceiling n ∧
      ∀ x : Word n, Starts (code machine 5) x → Evidence x 5 (decode p) := by
  obtain ⟨k,eq⟩ := Nat.le.dest (narrow big)
  obtain ⟨p,cost,all⟩ := all_inputs (Nat.le_trans (by decide : 1 ≤ 5) big) (enough big) eq
  exact ⟨p,Nat.le_trans cost (Nat.le_of_eq (accounting eq)),all⟩

theorem sandwich (big : 5 ≤ n) :
    (∀ x : Word n, Starts (code machine 5) x → Lower machine 5 x (budget n)) ∧
    ∃ p : Program (Pin n), p.size ≤ ceiling n ∧
      ∀ x : Word n, Starts (code machine 5) x → Evidence x 5 (decode p) := by
  refine ⟨?_,shared_upper big⟩
  intro x start
  have len := Nat.le_trans (Nat.le_add_right (n+n) (n+n))
    (Nat.le_trans (Nat.le_of_eq (Nat.mul_two _).symm) (Nat.le_of_lt (early big)))
  exact lower_at (fits_prefix legal len start) start (Nat.le_trans (by decide : 2 ≤ 5) big)
    (early big)

end PNP.Pure.Tape.TraceBound.Sharp.Scan

#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.early
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.narrow
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.enough
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.accounting
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.shared_upper
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.sandwich
