import PNP.PureBinaryDigits

/-!
# A local certificate for strict binary succession

The pivot is a zero changed to one. Positions below the pivot change
from one to zero, and positions above it stay fixed. If no pivot exists
then the two fields do not satisfy succession, including at overflow.
-/

namespace PNP.Pure.Tape.TraceBound.Binary

open PNP.Pure.Tape.Universal

variable {i j k : Nat} {b c : Bool} {f g : Nat → Bool}

def Carry (k : Nat) (f g : Nat → Bool) : Prop :=
  ∃ p, p < k ∧ f p = false ∧ g p = true ∧
    (∀ j, j < p → f j = true ∧ g j = false) ∧
    (∀ j, j < k → p < j → f j = g j)

theorem push_eq (eq : push i b = push j c) : i = j ∧ b = c :=
  have both := (read_push i b).symm.trans
    ((congrArg (readDigit 1) eq).trans (read_push j c))
  ⟨congrArg Prod.fst both,
    (dig_push_zero i b).symm.trans ((congrArg (fun v => dig v 0) eq).trans (dig_push_zero j c))⟩

theorem push_step :
    push i b + 1 = push j c ↔
      (b = false ∧ c = true ∧ i = j) ∨
      (b = true ∧ c = false ∧ i+1 = j) := by
  constructor
  · intro eq
    cases b with
    | false =>
      have h := push_eq (show push i true = push j c from eq)
      exact .inl ⟨rfl,h.2.symm,h.1⟩
    | true =>
      have h := push_eq ((plus_one i).symm.trans eq)
      exact .inr ⟨rfl,h.2.symm,h.1⟩
  · rintro (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩)
    · rfl
    · exact plus_one i

theorem carry_succ :
    Carry (k+1) f g ↔
      (f 0 = false ∧ g 0 = true ∧ num k (rest f) = num k (rest g)) ∨
      (f 0 = true ∧ g 0 = false ∧ Carry k (rest f) (rest g)) := by
  constructor
  · rintro ⟨p,lt,left,right,low,high⟩
    cases p with
    | zero =>
      exact .inl ⟨left,right,num_eq.mpr fun j hj =>
        high (j+1) (Nat.succ_lt_succ hj) (Nat.zero_lt_succ _)⟩
    | succ p =>
      have first := low 0 (Nat.zero_lt_succ _)
      exact .inr ⟨first.1,first.2,p,Nat.lt_of_succ_lt_succ lt,left,right,
        fun j hj => low (j+1) (Nat.succ_lt_succ hj),
        fun j hj hp => high (j+1) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hp)⟩
  · rintro (⟨left,right,eq⟩ | ⟨first,second,p,lt,left,right,low,high⟩)
    · refine ⟨0,Nat.zero_lt_succ _,left,right,fun j hj => (Nat.not_lt_zero j hj).elim,?_⟩
      intro j hj hp
      cases j with
      | zero => exact (Nat.lt_irrefl 0 hp).elim
      | succ j => exact num_eq.mp eq j (Nat.lt_of_succ_lt_succ hj)
    · refine ⟨p+1,Nat.succ_lt_succ lt,left,right,?_,?_⟩
      · intro j hj
        cases j with
        | zero => exact ⟨first,second⟩
        | succ j => exact low j (Nat.lt_of_succ_lt_succ hj)
      · intro j hj hp
        cases j with
        | zero => exact (Nat.not_lt_zero _ hp).elim
        | succ j => exact high j (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hp)

theorem carry_iff :
    num k f + 1 = num k g ↔ Carry k f g := by
  induction k generalizing f g with
  | zero =>
    exact ⟨fun h => (Nat.not_succ_le_zero 0 (Nat.le_of_eq h)).elim,
      fun h => h.elim fun _ p => (Nat.not_lt_zero _ p.1).elim⟩
  | succ k ih =>
    rw [num_succ,num_succ]
    refine push_step.trans (Iff.trans ?_ carry_succ.symm)
    exact ⟨fun h => h.elim Or.inl fun u => .inr ⟨u.1,u.2.1,ih.mp u.2.2⟩,
      fun h => h.elim Or.inl fun u => .inr ⟨u.1,u.2.1,ih.mpr u.2.2⟩⟩

theorem next_iff {M n : Nat} {z : Word M} :
    Next z n i j ↔ ∃ p, p ≤ n ∧ Lift.stream z (i+p) = false ∧ Lift.stream z (j+p) = true ∧
      (∀ u, u < p → Lift.stream z (i+u) = true ∧ Lift.stream z (j+u) = false) ∧
      (∀ u, u ≤ n → p < u → Lift.stream z (i+u) = Lift.stream z (j+u)) := by
  have h := carry_iff (k := n+1) (f := fun u => Lift.stream z (i+u))
    (g := fun u => Lift.stream z (j+u))
  constructor
  · intro eq
    obtain ⟨p,lt,b,c,low,high⟩ := h.mp eq
    exact ⟨p,Nat.le_of_lt_succ lt,b,c,low,fun u hu => high u (Nat.lt_succ_of_le hu)⟩
  · rintro ⟨p,le,b,c,low,high⟩
    exact h.mpr ⟨p,Nat.lt_succ_of_le le,b,c,low,fun u hu => high u (Nat.le_of_lt_succ hu)⟩

end PNP.Pure.Tape.TraceBound.Binary

#print axioms PNP.Pure.Tape.TraceBound.Binary.push_eq
#print axioms PNP.Pure.Tape.TraceBound.Binary.push_step
#print axioms PNP.Pure.Tape.TraceBound.Binary.carry_succ
#print axioms PNP.Pure.Tape.TraceBound.Binary.carry_iff
#print axioms PNP.Pure.Tape.TraceBound.Binary.next_iff
