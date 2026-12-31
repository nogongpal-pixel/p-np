import PNP.PurePeakSize
import PNP.PurePeakSlicing
import PNP.PureLiftProgram

/-!
# A constant or a positive pin at every position

Only the middle slot of each data triple and one delimiter
are used. All other positions may be set to zero.
-/

namespace PNP.Pure.Tape.Peak.Slices

open TraceBound Universal Lift

variable {N n m s t i j k a b p L R I : Nat}
variable {F : Family}

def strip (N : Nat) (x : Word n) : Word N := fun j =>
  if slot j.val = 1 then stream x (Lift.index j.val)
  else if j.val = 3*n+2 then true else false

theorem strip_reads (room : 3*n+2 < N) (x : Word n) : Reads x (strip N x) := by
  have mark (i : Nat) (le : i ≤ n) :
      stream (strip N x) (3*i+2) = (if 3*i+2 = 3*n+2 then true else false) := by
    have pos := Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 3 le) 2) room
    refine (in_word _ pos).trans (ite_eq_right ?_)
    exact fun eq => (by decide : 2 ≠ 1) ((at_triple i 2 (by decide)).2.symm.trans eq)
  refine ⟨⟨(mark _ (Nat.le_refl _)).trans (ite_eq_left rfl),?_⟩,?_⟩
  · intro i hi
    refine (mark i (Nat.le_of_lt hi)).trans (ite_eq_right ?_)
    exact Nat.ne_of_lt (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hi
      (Nat.zero_lt_succ 2)) 2)
  · intro i hi
    have pos := Nat.lt_of_succ_lt (Nat.lt_of_le_of_lt
      (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (Nat.le_of_lt hi)) 2) room)
    have h := at_triple i 1 (by decide)
    refine (in_word _ pos).trans ?_
    exact (ite_eq_left h.2).trans (congrArg (stream x) h.1)

theorem strip_available (n N : Nat) : Available (raw n) (strip N) := by
  intro j
  cases Nat.decEq (slot j.val) 1 with
  | isFalse h =>
    exact (Run.lit (raw n) (if j.val = 3*n+2 then true else false)).agree
      fun _ => (ite_eq_right h).symm
  | isTrue h =>
    cases Nat.decLt (Lift.index j.val) n with
    | isTrue lt =>
      exact (Run.pin (raw n) ⟨_,lt⟩).agree fun x =>
        ((ite_eq_left h).trans (in_word x lt)).symm
    | isFalse off =>
      exact (Run.lit (raw n) false).agree fun x =>
        ((ite_eq_left h).trans (show stream x (Lift.index j.val) = false from
          dite_eq_right off)).symm

def Contains (F : Family) (N n : Nat) :=
  ∀ x : Word n, maximal n x ↔ F N (strip N x)

theorem project (sub : Contains F N n) (p : Program (Fin N)) (ok : Solves p (F N)) :
    ∃ q : Program (Fin n), q.size ≤ p.size ∧ Solves q (maximal n) := by
  obtain ⟨q,le,yes⟩ := Available.substitute p (strip_available n N)
  exact ⟨q,le,fun x => (sub x).trans ((ok _).trans (bit_congr (yes x).symm))⟩

theorem cost (sub : Contains F N n) {p : Program (Fin N)} (ok : Solves p (F N)) :
    2^n ≤ (n+6)*p.size+(n+3) := by
  obtain ⟨q,le,solves⟩ := project sub p ok
  exact Nat.le_trans (Count.strict (hardest _) solves)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _)

end PNP.Pure.Tape.Peak.Slices

#print axioms PNP.Pure.Tape.Peak.Slices.strip_reads
#print axioms PNP.Pure.Tape.Peak.Slices.strip_available
#print axioms PNP.Pure.Tape.Peak.Slices.project
#print axioms PNP.Pure.Tape.Peak.Slices.cost
