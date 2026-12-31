import PNP.PureCursorSeek
import PNP.PureControl
import PNP.PureHeads
import PNP.PureLiftWork

/-!
# Access to input bits and the terminal index

Compile a closed register test to finite control and then to a
one-tape machine. This applies to tests on every word, including
the empty word and words with a malformed encoding.
-/

namespace PNP.Pure.Tape.Cursor

variable {n k i : Nat} {F : Family}

theorem decidable_in_p (test : Checks 0 (fun n x _ => F n x)) : InP F := by
  obtain ⟨_,_,pt,h⟩ := test.close
  obtain ⟨_,_,C,_,poly,good⟩ := compile pt h
  exact Heads.in_p C poly good

theorem zero_bit (i : Nat) : i = 0 ↔ (i == 0) = true := by
  cases i
  · exact ⟨fun _ => rfl,fun _ => rfl⟩
  · exact ⟨fun h => (nomatch h),fun h => (nomatch h)⟩

theorem reg_zero (a : i < k) : Checks k (fun _ _ e => e i = 0) :=
  ⟨atZero i,_,.constant 1,fun _ _ _ s m =>
    ⟨s,s i == 0,⟨1,Nat.le_refl _,.test ..⟩,m,
      (show _ = 0 ↔ s i = 0 from ⟨fun eq => (m.same i a).trans eq,
        fun eq => (m.same i a).symm.trans eq⟩).trans (zero_bit _)⟩⟩

theorem reg_end (a : i < k) : Checks k (fun n _ e => e i = n) := by
  refine ⟨edge i,_,.constant 1,fun n x e s m => ⟨s,_,edge_ok x s i,m,?_⟩⟩
  change e i = n ↔ _
  rw [←m.same _ a]
  exact edge_iff x (m.bound _)

def readBit (i : Nat) : Cmd := .test i (fun _ v => v.getD false)

theorem bit_ok (x : Word n) (s : Store) (i : Nat) :
    Takes x (readBit i) s s (Lift.stream x (s i)) 1 := by
  have eq : (Heads.look x (s i)).getD false = Lift.stream x (s i) := by
    unfold Heads.look Lift.stream
    by_cases h : s i < n
    · rw [dite_eq_left h,dite_eq_left h]
      rfl
    · rw [dite_eq_right h,dite_eq_right h]
      rfl
  rw [← eq]
  exact ⟨1,Nat.le_refl _,.test ..⟩

theorem reg_bit (a : i < k) : Checks k (fun _ x e => Lift.stream x (e i) = true) := by
  refine ⟨readBit i,_,.constant 1,fun n x e s m => ⟨s,_,bit_ok x s i,m,?_⟩⟩
  rw [m.same _ a]

end PNP.Pure.Tape.Cursor

#print axioms PNP.Pure.Tape.Cursor.decidable_in_p
#print axioms PNP.Pure.Tape.Cursor.zero_bit
#print axioms PNP.Pure.Tape.Cursor.reg_zero
#print axioms PNP.Pure.Tape.Cursor.reg_end
#print axioms PNP.Pure.Tape.Cursor.bit_ok
#print axioms PNP.Pure.Tape.Cursor.reg_bit
