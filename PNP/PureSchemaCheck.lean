import PNP.PureUniversal

/-!
# A layout check with a separate certificate region

Every header position and the entire first flagged triple must fit
within the main word. This strengthens the layout test. It makes no
additional demand that an arbitrary header describe a legal machine.
-/

namespace PNP.Pure.Tape.Universal.Strict

open Cursor

def Shape {M : Nat} (x : Word M) (L R n : Nat) :=
  Universal.Shape x L R n ∧ headSize R + 3*(n+1) ≤ L

def check : Family :=
  fun M x => ∃ L, L ≤ M ∧ ∃ R, R ≤ M ∧ ∃ n, n ≤ M ∧
    Shape x L R n ∧ Tableau (data x L R) L R n

def language : Family :=
  fun L u => ∃ y : Word (certSize L), check (L + certSize L) (append u y)

theorem shape_readable {A : Type} {C : Ctx A} {L R n : A → Nat}
    (l : Var C L) (r : Var C R) (s : Var C n) :
    Holds C (fun _ x v => Shape x (L v) (R v) (n v)) :=
  (Universal.shape_readable l r s).and
    (((header_form r.expr).add ((Cursor.number C 3).mul s.expr.next)).le l)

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
  ⟨check, check_in_p, fun _ _ => Iff.rfl⟩

theorem language_np : InNP language :=
  Transfer.of_width language_width certSize_poly

variable {M L R n i j : Nat} {x : Word M}

theorem Shape.head_bound (form : Shape x L R n) : headSize R ≤ L :=
  Nat.le_trans (Nat.le_add_right _ _) form.2

theorem Shape.table_bound (form : Shape x L R n) {t q a u b w : Nat}
    (ht : t < 6) (hq : q ≤ R) (ha : a ≤ R) (hu : u ≤ R) (hb : b ≤ R) (hw : w ≤ R) :
    spot R t q a u b w < L :=
  Nat.lt_of_lt_of_le (spot_lt ht hq ha hu hb hw) form.head_bound

theorem Shape.triple_bound (form : Shape x L R n) (h : i ≤ n) (d : j < 3) :
    headSize R + (3*i+j) < L := by
  have cell : 3*i+j < 3*(i+1) := Nat.add_lt_add_left d _
  have high := Nat.lt_of_lt_of_le cell (Nat.mul_le_mul_left 3 (Nat.succ_le_succ h))
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left high _) form.2

theorem check_implies (h : check M x) : Universal.check M x := by
  obtain ⟨l, el, r, er, k, ek, form, table⟩ := h
  exact ⟨l, el, r, er, k, ek, form.1, table⟩

theorem check_iff (form : Shape x L R n) :
    check M x ↔ Tableau (data x L R) L R n := by
  constructor
  · exact fun h => (Universal.check_iff form.1).mp (check_implies h)
  · intro ok
    have len : L ≤ M := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq form.1.1)
    have ni : n ≤ L := Nat.le_trans (Nat.le_add_right _ _) form.1.2.2.2.1
    exact ⟨L, len, R, Nat.le_trans form.1.2.2.1 len, n, Nat.le_trans ni len, form, ok⟩

theorem check_agrees (form : Shape x L R n) : check M x ↔ Universal.check M x :=
  (check_iff form).trans (Universal.check_iff form.1).symm

theorem language_implies {u : Word L} (h : language L u) : Universal.language L u :=
  h.elim fun y pass => ⟨y, check_implies pass⟩

end PNP.Pure.Tape.Universal.Strict

#print axioms PNP.Pure.Tape.Universal.Strict.shape_readable
#print axioms PNP.Pure.Tape.Universal.Strict.check_in_p
#print axioms PNP.Pure.Tape.Universal.Strict.language_width
#print axioms PNP.Pure.Tape.Universal.Strict.language_np
#print axioms PNP.Pure.Tape.Universal.Strict.Shape.head_bound
#print axioms PNP.Pure.Tape.Universal.Strict.Shape.table_bound
#print axioms PNP.Pure.Tape.Universal.Strict.Shape.triple_bound
#print axioms PNP.Pure.Tape.Universal.Strict.check_implies
#print axioms PNP.Pure.Tape.Universal.Strict.check_iff
#print axioms PNP.Pure.Tape.Universal.Strict.check_agrees
#print axioms PNP.Pure.Tape.Universal.Strict.language_implies
