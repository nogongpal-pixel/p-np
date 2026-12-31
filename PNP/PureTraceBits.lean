import PNP.PureTraceAddress

/-!
# Saturating a binary coordinate

An overflow sets all retained bits to one. There is no comparison
with a variable threshold. One disjunction of the high bits can be
shared by all the low bits of one field.
-/

namespace PNP.Pure.Tape.TraceBound

variable {n r i j v w : Nat}

def top : Nat → Nat
  | 0 => 0
  | r+1 => push (top r) true

theorem top_succ (r : Nat) : top r + 1 = 2^r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change top r * 2 + 2 = 2^r * 2
    exact (Nat.succ_mul (top r) 2).symm.trans (congrArg (· * 2) ih)

theorem top_digit (r j : Nat) (lo : j < r) : dig (top r) j = true := by
  induction r generalizing j with
  | zero => exact (Nat.not_lt_zero _ lo).elim
  | succ r ih =>
    cases j with
    | zero => exact dig_push_zero _ _
    | succ j => exact (dig_push_next _ _ _).trans (ih j (Nat.lt_of_succ_lt_succ lo))

theorem top_iff : i ≤ top r ↔ i < 2^r :=
  ⟨fun h => Nat.lt_of_lt_of_eq (Nat.succ_le_succ h) (top_succ r),
   fun h => Nat.le_of_lt_succ (Nat.lt_of_lt_of_eq h (top_succ r).symm)⟩

def clip (r i : Nat) := if i ≤ top r then i else top r

theorem clip_le (r i : Nat) : clip r i ≤ top r :=
  if lo : i ≤ top r then Nat.le_trans (Nat.le_of_eq (ite_eq_left lo)) lo
  else Nat.le_of_eq (ite_eq_right lo)

theorem clip_low (lo : i ≤ top r) : clip r i = i := ite_eq_left lo

theorem clip_high (hi : ¬i ≤ top r) : clip r i = top r := ite_eq_right hi

theorem split_digit (v : Nat) : ∃ i b, v = push i b := by
  induction v with
  | zero => exact ⟨0,false,rfl⟩
  | succ v ih =>
    obtain ⟨i,b,rfl⟩ := ih
    cases b with
    | false => exact ⟨i,true,rfl⟩
    | true => exact ⟨i+1,false,(Nat.succ_mul i 2).symm⟩

theorem half_lt {b : Bool} (low : push i b < 2^(w+1)) : i < 2^w :=
  Nat.lt_of_not_ge fun high =>
    Nat.not_le_of_lt low (Nat.le_trans (Nat.mul_le_mul_right 2 high) (Nat.le_add_right _ _))

theorem beyond (low : v < 2^r) (hi : r ≤ j) : dig v j = false := by
  induction r generalizing v j with
  | zero =>
    have eq := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ low)
    exact (congrArg (fun u => dig u j) eq).trans (dig_zero j)
  | succ r ih =>
    cases j with
    | zero => exact (Nat.not_lt_zero _ hi).elim
    | succ j =>
      obtain ⟨i,b,rfl⟩ := split_digit v
      exact (dig_push_next _ _ _).trans (ih (half_lt low) (Nat.le_of_succ_le_succ hi))

theorem all_low (fits : v < 2^w)
    (clear : ∀ j, j < w → r ≤ j → dig v j = false) : v < 2^r := by
  induction w generalizing v r with
  | zero =>
    have eq := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ fits)
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq eq) (Nat.pow_pos (Nat.zero_lt_succ _))
  | succ w ih =>
    obtain ⟨i,b,rfl⟩ := split_digit v
    have tail : ∀ j, j < w → r ≤ j+1 → dig i j = false :=
      fun j lo hi => (dig_push_next i b j).symm.trans (clear _ (Nat.succ_lt_succ lo) hi)
    cases r with
    | zero =>
      have small := ih (r := 0) (half_lt fits) (fun j lo _ => tail _ lo (Nat.zero_le _))
      have z := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ small)
      have off := (dig_push_zero i b).symm.trans (clear 0 (Nat.zero_lt_succ _) (Nat.le_refl _))
      subst b
      subst i
      exact Nat.zero_lt_succ _
    | succ r =>
      exact push_lt (ih (half_lt fits) (fun j lo hi => tail j lo (Nat.succ_le_succ hi))) b

def highBit (r : Nat) (axis : Fin 6) (j : Fin (n+1)) (y : Input (Pin n)) :=
  if r < j.val then y (axis,j) else false

def overflow (r : Nat) (axis : Fin 6) (y : Input (Pin n)) :=
  Pure.any (fun j => highBit r axis j y) (positions (n+1))

theorem overflow_off (r : Nat) (axis : Fin 6) (y : Input (Pin n))
    (digits : ∀ j : Fin (n+1), y (axis,j) = dig v j.val)
    (low : v ≤ top (r+1)) : overflow r axis y = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨j,_,yes⟩ := (any_iff _ _).mp hit
  unfold highBit at yes
  if hi : r < j.val then
    exact Bool.false_ne_true (((digits j).trans (beyond (top_iff.mp low) hi)).symm.trans
      ((ite_eq_left hi).symm.trans yes))
  else
    exact Bool.false_ne_true ((ite_eq_right hi).symm.trans yes)

theorem overflow_on (r : Nat) (axis : Fin 6) (y : Input (Pin n))
    (digits : ∀ j : Fin (n+1), y (axis,j) = dig v j.val)
    (fits : v ≤ top (n+1)) (high : ¬v ≤ top (r+1)) : overflow r axis y = true := by
  cases eq : overflow r axis y with
  | true => rfl
  | false =>
    exfalso
    apply high
    apply top_iff.mpr
    apply all_low (top_iff.mp fits)
    intro j lo hi
    apply Bool.eq_false_iff.mpr
    intro hit
    apply Bool.eq_false_iff.mp eq
    apply (any_iff _ _).mpr
    exact ⟨⟨j,lo⟩,positions_all _ _,(ite_eq_left hi).trans ((digits ⟨j,lo⟩).trans hit)⟩

def shrink (le : r ≤ n) (y : Input (Pin n)) : Input (Pin r) :=
  fun p => y (p.1,⟨p.2.val,Nat.lt_of_lt_of_le p.2.isLt (Nat.succ_le_succ le)⟩) ||
    overflow r p.1 y

theorem shrink_digit (le : r ≤ n) (axis : Fin 6) (j : Fin (r+1)) (y : Input (Pin n))
    (digits : ∀ i : Fin (n+1), y (axis,i) = dig v i.val)
    (fits : v ≤ top (n+1)) : shrink le y (axis,j) = dig (clip (r+1) v) j.val := by
  let i : Fin (n+1) := ⟨j.val,Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_succ le)⟩
  change (y (axis,i) || overflow r axis y) = _
  if low : v ≤ top (r+1) then
    rw [overflow_off r axis y digits low,clip_low low,digits i]
    change (dig v j.val || false) = dig v j.val
    cases dig v j.val <;> rfl
  else
    rw [overflow_on r axis y digits fits low,clip_high low,top_digit _ _ j.isLt]
    cases y (axis,i) <;> rfl


end PNP.Pure.Tape.TraceBound

#print axioms PNP.Pure.Tape.TraceBound.top_succ
#print axioms PNP.Pure.Tape.TraceBound.top_digit
#print axioms PNP.Pure.Tape.TraceBound.top_iff
#print axioms PNP.Pure.Tape.TraceBound.clip_le
#print axioms PNP.Pure.Tape.TraceBound.clip_low
#print axioms PNP.Pure.Tape.TraceBound.clip_high
#print axioms PNP.Pure.Tape.TraceBound.split_digit
#print axioms PNP.Pure.Tape.TraceBound.half_lt
#print axioms PNP.Pure.Tape.TraceBound.beyond
#print axioms PNP.Pure.Tape.TraceBound.all_low
#print axioms PNP.Pure.Tape.TraceBound.overflow_off
#print axioms PNP.Pure.Tape.TraceBound.overflow_on
#print axioms PNP.Pure.Tape.TraceBound.shrink_digit
