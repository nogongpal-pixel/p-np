import PNP.PureTreeGate

/-!
# The part of a witness visible from a fixed input

The zero extension of a concatenation agrees with the zero extension
of its second word even beyond the end. Under a guard, agreement through
the end of the virtual certificate suffices for the same verification
result. Without a guard a zero witness works at every length.
-/

namespace PNP.Pure.Tape.Tree

open PNP.Pure.Tape.Lift PNP.Pure.Tape.Universal

variable {n m k L : Nat} {x : Word n} {u : Word m} {v : Word k}

def zeros (m : Nat) : Word m := fun _ => false

theorem right_all (x : Word n) (u : Word m) (j : Nat) :
    stream (append x u) (n+j) = stream u j := by
  rcases Nat.lt_or_ge j m with lt | ge
  · exact stream_right x u lt
  · have late := Nat.add_le_add_left ge n
    have off : stream (append x u) (n+j) = false := dite_eq_right (Nat.not_lt_of_ge late)
    have none : stream u j = false := dite_eq_right (Nat.not_lt_of_ge ge)
    exact off.trans none.symm

theorem zeros_off (m i : Nat) : stream (zeros m) i = false := by
  rcases Nat.lt_or_ge i m with lt | ge
  · exact in_word _ lt
  · exact dite_eq_right (Nat.not_lt_of_ge ge)

theorem append_zeros (x : Word n) (m i : Nat) :
    stream (append x (zeros m)) i = stream x i := by
  rcases Nat.lt_or_ge i n with lt | ge
  · exact stream_left _ _ lt
  · obtain ⟨j,rfl⟩ := difference ge
    have off : stream x (n+j) = false := dite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right n j))
    exact (right_all _ _ _).trans ((zeros_off _ _).trans off.symm)

theorem inactive (no : ¬Live n x) (m : Nat) : verifier (n+m) (append x (zeros m)) := by
  intro L _ found
  have old : Gate x L := found.transfer (fun j _ => append_zeros x m j)
  exact (no ⟨L,old.index,old⟩).elim

theorem prefix_same (x : Word n) (same : ∀ j, j < k → stream u j = stream v j)
    (i : Nat) (hi : i < n+k) :
    stream (append x u) i = stream (append x v) i := by
  rcases Nat.lt_or_ge i n with lt | ge
  · exact (stream_left x u lt).trans (stream_left x v lt).symm
  · obtain ⟨j,rfl⟩ := difference ge
    exact (right_all x u j).trans
      ((same j (Nat.lt_of_add_lt_add_left hi)).trans (right_all x v j).symm)

theorem view_agrees
    (same : ∀ j, j < Wide.start L + certSize L → stream u j = stream v j)
    (i : Nat) (hi : i < L+certSize L) :
    stream (Wide.view u L (L+certSize L)) i = stream (Wide.view v L (L+certSize L)) i := by
  rcases Nat.lt_or_ge i L with lt | ge
  · have inside : 3*i+2 < Wide.start L :=
      full_tag (Nat.le_refl _) (Nat.lt_add_right (Wide.padding L) lt)
    have early := Nat.lt_add_right (certSize L) (Nat.le_of_succ_le inside)
    exact (Wide.view_left hi lt).trans ((same _ early).trans (Wide.view_left hi lt).symm)
  · obtain ⟨j,rfl⟩ := difference ge
    have late := Nat.add_lt_add_left (Nat.lt_of_add_lt_add_left hi) (Wide.start L)
    exact (Wide.view_right hi).trans ((same _ late).trans (Wide.view_right hi).symm)

theorem Gate.agrees (g : Gate x L) (room : Wide.start L + certSize L ≤ n+k)
    (same : ∀ i, i < k → stream u i = stream v i) :
    verifier (n+m) (append x u) ↔ verifier (n+k) (append x v) :=
  have seen := view_agrees (L := L)
    (fun j hj => prefix_same x same j (Nat.lt_of_lt_of_le hj room))
  (g.extend u).checked.trans
    ((Branch.respects check_in_p _ _ rfl seen).trans (g.extend v).checked.symm)

theorem Gate.double (g : Gate x L) : Wide.start L + certSize L ≤ n+n :=
  Nat.add_le_add g.bound (Nat.le_trans (Nat.le_add_left _ _) g.room)

end PNP.Pure.Tape.Tree

#print axioms PNP.Pure.Tape.Tree.right_all
#print axioms PNP.Pure.Tape.Tree.zeros_off
#print axioms PNP.Pure.Tape.Tree.append_zeros
#print axioms PNP.Pure.Tape.Tree.inactive
#print axioms PNP.Pure.Tape.Tree.prefix_same
#print axioms PNP.Pure.Tape.Tree.view_agrees
#print axioms PNP.Pure.Tape.Tree.Gate.agrees
#print axioms PNP.Pure.Tape.Tree.Gate.double
