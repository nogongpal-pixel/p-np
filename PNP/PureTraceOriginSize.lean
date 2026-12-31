import PNP.PureTraceOrigin
import PNP.PureArityInputs
import PNP.PureHostileOrder

/-!
# A linear lower bound on the full address space

Every one of the n+1 column bits must influence the answer at time
zero. This yields an unconditional lower bound, even though the machine
accepts every input in exactly two steps.
-/

namespace PNP.Pure.Tape.TraceBound.Origin

open Universal

variable {n R : Nat} {p : Program (Pin n)} {x : Word n}

theorem off_power (k j : Nat) (ne : k ≠ j) : dig (2^k) j = false := by
  induction k generalizing j with
  | zero =>
    cases j with
    | zero => exact (ne rfl).elim
    | succ j => exact dig_zero _
  | succ k ih =>
    change dig (push (2^k) false) j = false
    cases j with
    | zero => exact dig_push_zero _ _
    | succ j =>
      exact (dig_push_next _ _ _).trans (ih j (fun same => ne (congrArg Nat.succ same)))

def columns : List (Pin n) → List (Fin (n+1))
  | [] => []
  | p::l => p.2 :: columns l

theorem columns_length (l : List (Pin n)) : (columns l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg Nat.succ ih

theorem column_in {l : List (Pin n)} {i : Pin n} (mem : i ∈ l) : i.2 ∈ columns l := by
  induction mem with
  | head l => exact .head _
  | tail a _ ih => exact .tail _ ih

theorem matters {l : List (Pin n)} (keep : Hostile.Determines p l)
    (size : TableauProof.Fits machine (2^n) R n)
    (start : Starts (code machine R) x) (valid : Evidence x R (decode p)) (late : 2 ≤ 2^n)
    (k : Fin (n+1)) : k ∈ columns l := by
  cases Arity.either_mem k (columns l) with
  | inl h => exact h
  | inr miss =>
    have same : decode p 2 0 0 0 0 0 = decode p 2 0 (2^k.val) 0 0 0 := by
      apply keep
      intro i mem
      have diff : k.val ≠ i.2.val := fun eq =>
        miss ((Fin.ext eq : k = i.2).symm ▸ column_in mem)
      unfold address
      if col : i.1.val = 2 then
        rw [ite_eq_left col,ite_eq_left col,dig_zero,off_power _ _ diff]
      else
        rw [ite_eq_right col,ite_eq_right col]
    have yes := (forces_origin size start valid late (Nat.zero_le _)).mpr rfl
    have low := Nat.pow_le_pow_right (Nat.zero_lt_succ 1) (Nat.le_of_lt_succ k.isLt)
    have eq := (forces_origin size start valid late low).mp (same.symm.trans yes)
    exact (Nat.ne_of_lt (Nat.pow_pos (Nat.zero_lt_succ 1)) eq.symm).elim

theorem origin_arity (size : TableauProof.Fits machine (2^n) R n)
    (start : Starts (code machine R) x) (valid : Evidence x R (decode p)) (late : 2 ≤ 2^n) :
    n + p.negs ≤ p.size := by
  obtain ⟨l,bound,keep⟩ := Hostile.arity_bound p
  have count := Arity.distinct_bound (positions_unique (n+1)) (columns l)
    (fun i _ => matters keep size start valid late i)
  rw [positions_length,columns_length] at count
  have cost := Nat.le_trans (Nat.add_le_add_right count p.negs) bound
  rw [Nat.succ_add] at cost
  exact Nat.le_of_succ_le_succ cost

theorem origin_neg (size : TableauProof.Fits machine (2^n) R n)
    (start : Starts (code machine R) x) (valid : Evidence x R (decode p)) (late : 2 ≤ 2^n) :
    0 < p.negs := by
  apply Nat.lt_of_not_ge
  intro low
  obtain ⟨_,_,check⟩ := Hostile.increasing_program p (Nat.eq_zero_of_le_zero low)
  have up : Sub (address n 2 0 0 0 0 0) (address n 2 0 1 0 0 0) := by
    intro i hit
    unfold address at *
    if col : i.1.val = 2 then
      rw [ite_eq_left col,dig_zero] at hit
      exact (Bool.false_ne_true hit).elim
    else
      rw [ite_eq_right col] at hit
      rw [ite_eq_right col]
      exact hit
  have zeroHit := (forces_origin size start valid late (Nat.zero_le _)).mpr rfl
  have oneBad := (forces_origin size start valid late (Nat.le_of_succ_le late)).mp
    (check.increasing up zeroHit)
  exact Nat.noConfusion oneBad

theorem origin_size (size : TableauProof.Fits machine (2^n) R n)
    (start : Starts (code machine R) x) (valid : Evidence x R (decode p)) (late : 2 ≤ 2^n) :
    n < p.size :=
  Nat.le_trans (Nat.add_le_add_left (origin_neg size start valid late) n)
    (origin_arity size start valid late)

theorem origin_legal : Legal machine 4 := ⟨by decide,Nat.le_refl _,Nat.le_refl _⟩

theorem linear_cone : PolyCone id := by
  obtain ⟨K,large⟩ := Balance.eventual (Poly.variableN.add .variableN)
  refine ⟨Pair,Pair,machine,4,headSize 4 + K,timed,origin_legal,Nat.le_add_right _ _,?_⟩
  intro n hn x start
  have len := large n (Nat.le_trans (Nat.le_add_left _ _) hn)
  have size := fits_prefix origin_legal len start
  have late := Nat.le_trans (show 2 ≤ 4 by decide) size.2.2.1
  exact ⟨yes x late,exact_evidence machine size start (yes x late),
    fun _ valid => origin_size size start valid late⟩

theorem no_common_cap {s : Nat → Nat} (le : ∀ n, s n ≤ n) : ¬Cofinal s :=
  fun often => disjoint (linear_cone.mono le).cone often

end PNP.Pure.Tape.TraceBound.Origin

#print axioms PNP.Pure.Tape.TraceBound.Origin.off_power
#print axioms PNP.Pure.Tape.TraceBound.Origin.columns_length
#print axioms PNP.Pure.Tape.TraceBound.Origin.column_in
#print axioms PNP.Pure.Tape.TraceBound.Origin.matters
#print axioms PNP.Pure.Tape.TraceBound.Origin.origin_arity
#print axioms PNP.Pure.Tape.TraceBound.Origin.origin_neg
#print axioms PNP.Pure.Tape.TraceBound.Origin.origin_size
#print axioms PNP.Pure.Tape.TraceBound.Origin.origin_legal
#print axioms PNP.Pure.Tape.TraceBound.Origin.linear_cone
#print axioms PNP.Pure.Tape.TraceBound.Origin.no_common_cap
