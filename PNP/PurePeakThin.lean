import PNP.PurePeakLadder
import PNP.PurePruneParity

/-!
# Positive words supported on a single short block

The marker fixes the arity. Outside the marker and the data
positions every main-word bit must be zero.
-/

namespace PNP.Pure.Tape.Peak.Slices

open TraceBound Universal Lift

variable {N n m s t i j k a b p L R I : Nat}
variable {z : Word N} {x : Word n}

def Thin (z : Word N) (a n : Nat) :=
  3*n+2 < a ∧ Gap z n ∧
  ∀ j, j < a → stream z j = true → j = 3*n+2 ∨ ∃ i, i ≤ n ∧ i < n ∧ 3*i+1 = j

theorem representation (j : Nat) : 3*Lift.index j + slot j = j := by
  induction j using slot.induct with
  | case1 => rfl
  | case2 => rfl
  | case3 => rfl
  | case4 j ih =>
    change 3*(Lift.index j+1)+slot j = _
    rw [Nat.mul_succ, Nat.add_right_comm, ih]

theorem strip_thin (room : 3*n+2 < N) (x : Word n) :
    Thin (strip N x) N n := by
  refine ⟨room,(strip_reads room x).1,?_⟩
  intro j hj h
  have bit := (in_word (strip N x) hj).symm.trans h
  change (if slot j = 1 then stream x (Lift.index j)
    else if j = 3*n+2 then true else false) = true at bit
  cases Nat.decEq (slot j) 1 with
  | isTrue e =>
    have small : Lift.index j < n := Nat.lt_of_not_ge fun ge => by
      rw [ite_eq_left e] at bit
      unfold stream at bit
      rw [dite_eq_right (Nat.not_lt_of_ge ge)] at bit
      exact Bool.false_ne_true bit
    exact .inr ⟨_,Nat.le_of_lt small,small,e ▸ representation j⟩
  | isFalse off =>
    rw [ite_eq_right off] at bit
    cases Nat.decEq j (3*n+2) with
    | isTrue mark => exact .inl mark
    | isFalse miss =>
      rw [ite_eq_right miss] at bit
      exact (Bool.false_ne_true bit).elim

variable {v : Word N} {w : Word m}

theorem Thin.change (h : Thin z a n) (eq : ∀ i, i < a → stream w i = stream z i) :
    Thin w a n := by
  have hi := fun i (h' : i < n) =>
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (Nat.le_of_lt h')) 2) h.1
  exact ⟨h.1,⟨(eq _ h.1).trans h.2.1.1,
      fun i lt => (eq _ (hi i lt)).trans (h.2.1.2 i lt)⟩,
    fun j lt b => h.2.2 j lt ((eq j lt).symm.trans b)⟩

theorem Thin.one (h : Thin z N n) (f : Thin v N n)
    (data : ∀ i, i < n → stream z (3*i+1) = stream v (3*i+1)) (j : Fin N) :
    z j = true → v j = true := by
  intro bit
  rcases h.2.2 j j.isLt ((in_word _ j.isLt).trans bit) with e | ⟨i,_,lt,e⟩
  · exact (in_word v j.isLt).symm.trans ((congrArg (stream v) e).trans f.2.1.1)
  · apply (in_word v j.isLt).symm.trans
    rw [← e, ← data i lt, e]
    exact (in_word z j.isLt).trans bit

theorem Thin.represent (h : Thin z N n) :
    ∃ v ∈ words n, Same (strip N v) z := by
  let u : Word n := fun i => stream z (3*i.val+1)
  obtain ⟨v,mem,e⟩ := representatives u
  have read : ∀ i, i < n → stream (strip N v) (3*i+1) = stream z (3*i+1) :=
    fun i hi => ((strip_reads h.1 v).2 i hi).trans ((in_word v hi).trans (e _))
  have f := strip_thin h.1 v
  exact ⟨v,mem,fun j => bits_eq ⟨f.one h read j,h.one f (fun i hi => (read i hi).symm) j⟩⟩

open Cursor

theorem thin_form {A : Type} {C : Ctx A} {d r : A → Nat} (h : Var C d) (u : Var C r) :
    Holds C (fun _ z v => Thin z (d v) (r v)) := by
  unfold Thin
  have endPos := ((Cursor.number _ 3).mul u.expr).next.next
  refine ((endPos.le h).and (endPos.eq h).not).congr ?_ |>.and ((gap_form u).and ?_)
  · exact fun _ _ _ => ⟨fun lt => ⟨Nat.le_of_lt lt,Nat.ne_of_lt lt⟩,
      fun g => Nat.lt_of_le_of_ne g.1 g.2⟩
  · apply h.below
    have j := current C
    refine j.expr.bit.imp ((endPos.prev.eq j).congr ?_ |>.or ?_)
    · exact fun _ _ _ => ⟨Eq.symm, Eq.symm⟩
    · apply Binary.exists_upTo u.prev
      have i := current C.more
      exact (i.lt u.prev.prev).and ((((Cursor.number _ 3).mul i.expr).next).eq j.prev)

end PNP.Pure.Tape.Peak.Slices

#print axioms PNP.Pure.Tape.Peak.Slices.representation
#print axioms PNP.Pure.Tape.Peak.Slices.strip_thin
#print axioms PNP.Pure.Tape.Peak.Slices.Thin.change
#print axioms PNP.Pure.Tape.Peak.Slices.Thin.one
#print axioms PNP.Pure.Tape.Peak.Slices.Thin.represent
#print axioms PNP.Pure.Tape.Peak.Slices.thin_form
