import PNP.PureUniversalAction
import PNP.PureEncoding

/-!
# One fixed language of bounded verification records

The input to the decision problem contains the source and a finite
machine header. Only the record is existentially quantified. The
verifier has one control table, one polynomial clock, and no promise
about the syntax of its input.
-/

namespace PNP.Pure.Tape.Universal

open Cursor

def check : Family :=
  fun M x => ∃ L, L ≤ M ∧ ∃ R, R ≤ M ∧ ∃ n, n ≤ M ∧
    Shape x L R n ∧ Tableau (data x L R) L R n

def language : Family :=
  fun L u => ∃ y : Word (certSize L), check (L + certSize L) (append u y)

theorem check_in_p : InP check := by
  apply Holds.closed
  unfold check
  apply some_pos
  apply some_pos
  apply some_pos
  have l := (current emptyCtx).prev.prev
  have r := (current emptyCtx.more).prev
  have n := current emptyCtx.more.more
  exact (shape_readable l r n).and (tableau_readable l r n)

theorem language_width : Window.AtWidth language certSize :=
  ⟨check,check_in_p,fun _ _ => Iff.rfl⟩

theorem language_np : InNP language :=
  Transfer.of_width language_width certSize_poly

theorem check_iff {M L R n : Nat} {x : Word M} (form : Shape x L R n) :
    check M x ↔ Tableau (data x L R) L R n := by
  constructor
  · rintro ⟨l,_,r,_,i,_,form',ok⟩
    obtain ⟨le,re,ne⟩ := shape_unique form' form
    rw [le,re,ne] at ok
    exact ok
  · intro ok
    have len : L ≤ M := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq form.1)
    have ni : n ≤ L := Nat.le_trans (Nat.le_add_right _ _) form.2.2.2.1
    exact ⟨L,len,R,Nat.le_trans form.2.2.1 len,n,Nat.le_trans ni len,form,ok⟩

end PNP.Pure.Tape.Universal

#print axioms PNP.Pure.Tape.Universal.check_in_p
#print axioms PNP.Pure.Tape.Universal.language_width
#print axioms PNP.Pure.Tape.Universal.language_np
#print axioms PNP.Pure.Tape.Universal.check_iff
