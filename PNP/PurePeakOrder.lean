import PNP.PurePeakBound
import PNP.PureUniform

/-!
# Comparing tables without equating functions

A lexicographic comparison only inspects columns strictly below t.
Tables of unequal ambient sizes may be compared through a prefix.
-/

namespace PNP.Pure.Tape.Peak

open TraceBound Universal Lift

variable {N n m s t i j k a b : Nat}


abbrev Bits := Nat → Bool

def Before (t : Nat) (f g : Bits) :=
  ∃ i, i < t ∧ f i = false ∧ g i = true ∧ ∀ j, j < i → f j = g j

def Agree (t : Nat) (f g : Bits) := ∀ i, i < t → f i = g i

variable {f g h : Bits}

theorem Agree.symm (a : Agree t f g) : Agree t g f := fun i hi => (a i hi).symm

theorem Before.change {u v : Bits} (lt : Before t f g)
    (left : Agree t f u) (right : Agree t g v) : Before t u v := by
  obtain ⟨i,hi,zero,one,all⟩ := lt
  refine ⟨i,hi,(left i hi).symm.trans zero,(right i hi).symm.trans one,?_⟩
  intro j hj
  have small := Nat.lt_trans hj hi
  exact (left j small).symm.trans ((all j hj).trans (right j small))

theorem Before.different (lt : Before t f g) (eq : Agree t f g) : False := by
  obtain ⟨i,hi,zero,one,_⟩ := lt
  exact Bool.false_ne_true (zero.symm.trans ((eq i hi).trans one))

theorem Before.trans (a : Before t f g) (b : Before t g h) : Before t f h := by
  obtain ⟨i,hi,z,o,e⟩ := a
  obtain ⟨j,hj,w,u,d⟩ := b
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · exact ⟨i,hi,z,(d i lt).symm.trans o,fun k hk => (e k hk).trans (d k (Nat.lt_trans hk lt))⟩
  · subst j
    exact (Bool.false_ne_true (w.symm.trans o)).elim
  · exact ⟨j,hj,(e j gt).trans w,u,fun k hk => (e k (Nat.lt_trans hk gt)).trans (d k hk)⟩

theorem Before.reverse (a : Before t f g) (b : Before t g f) : False :=
  (a.trans b).different fun _ _ => rfl

theorem compare (t : Nat) (f g : Bits) :
    Before t f g ∨ Before t g f ∨ Agree t f g := by
  induction t with
  | zero => exact .inr (.inr fun _ hi => (Nat.not_lt_zero _ hi).elim)
  | succ t ih =>
    rcases ih with ⟨i,lt,ok⟩ | ⟨i,lt,ok⟩ | e
    · exact .inl ⟨i,Nat.lt_succ_of_lt lt,ok⟩
    · exact .inr (.inl ⟨i,Nat.lt_succ_of_lt lt,ok⟩)
    · have decision (a b : Bool) :
          (a = false ∧ b = true) ∨ (b = false ∧ a = true) ∨ a = b := by
        cases a <;> cases b <;> decide
      rcases decision (f t) (g t) with lo | hi | same
      · exact .inl ⟨t,Nat.lt_succ_self _,lo.1,lo.2,e⟩
      · exact .inr (.inl ⟨t,Nat.lt_succ_self _,hi.1,hi.2,e.symm⟩)
      · refine .inr (.inr ?_)
        intro i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with less | eq
        · exact e i less
        · subst i
          exact same

theorem agree_word {x y : Word t} (same : Same x y) : Agree t (stream x) (stream y) :=
  fun _ hi => (in_word x hi).trans ((same _).trans (in_word y hi).symm)

theorem representative (t : Nat) (f : Bits) : ∃ x ∈ words t, Agree t (stream x) f := by
  obtain ⟨x,mem,h⟩ := representatives (takeWord f t)
  exact ⟨x,mem,fun _ hi => (in_word x hi).trans (h _)⟩

end PNP.Pure.Tape.Peak

#print axioms PNP.Pure.Tape.Peak.Agree.symm
#print axioms PNP.Pure.Tape.Peak.Before.change
#print axioms PNP.Pure.Tape.Peak.Before.different
#print axioms PNP.Pure.Tape.Peak.Before.trans
#print axioms PNP.Pure.Tape.Peak.Before.reverse
#print axioms PNP.Pure.Tape.Peak.compare
#print axioms PNP.Pure.Tape.Peak.agree_word
#print axioms PNP.Pure.Tape.Peak.representative
