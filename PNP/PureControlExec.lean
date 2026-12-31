import PNP.PureControlBuild

/-!
# Source executions induce paths in the linked control

The path keeps the final store and the Boolean answer. Its length is
at most the source cost, including when a loop iterates more than once.
-/

namespace PNP.Pure.Tape.Cursor.ControlCode

variable {n : Nat} {x : Word n} {A L R : Block} {c : Cmd}
  {s u v : Store} {a b : Bool} {t k : Nat}

theorem true_path (R : Block) (h : Yields A x s u true t) (l : Yields L x u v a k) :
    Yields (branchBlock A L R) x s v a (t+k+1) := by
  obtain ⟨i,hi,first⟩ := h
  obtain ⟨j,hj,second⟩ := l
  have tail := lift_path (left_link A L R) second
  exact ⟨i+j,Nat.le_succ_of_le (Nat.add_le_add hi hj),splice (test_link A L R) first tail⟩

theorem false_path (L : Block) (h : Yields A x s u false t) (r : Yields R x u v a k) :
    Yields (branchBlock A L R) x s v a (t+k+1) := by
  obtain ⟨i,hi,first⟩ := h
  obtain ⟨j,hj,second⟩ := r
  have tail := lift_path (right_link A L R) second
  exact ⟨i+j,Nat.le_succ_of_le (Nat.add_le_add hi hj),splice (test_link A L R) first tail⟩

theorem exit_path (h : Yields A x s u true t) : Yields (loopBlock A) x s u true (t+1) := by
  obtain ⟨i,hi,first⟩ := h
  exact ⟨i,Nat.le_succ_of_le hi,splice (loop_link A) first (.done u true)⟩

theorem again_path (h : Yields A x s u false t) (loop : Yields (loopBlock A) x u v true k) :
    Yields (loopBlock A) x s v true (t+k+1) := by
  obtain ⟨i,hi,first⟩ := h
  obtain ⟨j,hj,tail⟩ := loop
  exact ⟨i+j,Nat.le_succ_of_le (Nat.add_le_add hi hj),splice (loop_link A) first tail⟩

theorem assembled (h : Exec x c s u b t) : Yields (assemble c) x s u b t := by
  induction h with
  | test i f s =>
    exact ⟨1,Nat.le_refl _,.step (.done s _)⟩
  | move i d s =>
    exact ⟨1,Nat.le_refl _,.step (.done _ true)⟩
  | @branch c l r s u v b a t k _ _ first second =>
    cases b with
    | false => exact false_path (assemble l) first second
    | true => exact true_path (assemble r) first second
  | done _ first => exact exit_path first
  | more _ _ first rest => exact again_path first rest


end PNP.Pure.Tape.Cursor.ControlCode

#print axioms PNP.Pure.Tape.Cursor.ControlCode.true_path
#print axioms PNP.Pure.Tape.Cursor.ControlCode.false_path
#print axioms PNP.Pure.Tape.Cursor.ControlCode.exit_path
#print axioms PNP.Pure.Tape.Cursor.ControlCode.again_path
#print axioms PNP.Pure.Tape.Cursor.ControlCode.assembled
