import PNP.PureWideEmbedding
import PNP.PureWideTableau

/-!
# One verifier independent of the witness width

Embedding the universal language only needs a lower bound on the
available witness length at the encoded input sizes. A polynomial
upper bound is used separately for NP membership. The completeness
statement includes both uniform and circuit transfer.
-/

namespace PNP.Pure.Tape.Wide

open PNP.Pure.Tape.Lift PNP.Pure.Tape.Universal PNP.Pure.Tape.Cursor

variable {A : Type} {C : Ctx A} {L K : A → Nat} {q : Nat → Nat}

theorem check_read (l : Var C L) (k : Var C K) :
    Holds C (fun _ z x => check (K x) (view z (L x) (K x))) := by
  unfold check
  apply exists_upTo k
  apply exists_upTo k.prev
  apply exists_upTo k.prev.prev
  have ll := l.prev.prev.prev
  have kk := k.prev.prev.prev
  have s := (current C).prev.prev
  have r := (current C.more).prev
  have n := current C.more.more
  exact (shape_read ll kk s r n).and (tableau_read ll kk s r n)

theorem verifier_in_p : InP verifier := by
  apply Holds.closed
  unfold verifier
  apply some_pos
  apply some_pos
  have l := (current emptyCtx).prev
  have k := current emptyCtx.more
  exact (gap_form l).and (((l.expr.add (size_form l.expr)).eq k).and (check_read l k))

theorem target_width (q : Nat → Nat) : Window.AtWidth (target q) q :=
  ⟨verifier,verifier_in_p,fun _ _ => Iff.rfl⟩

theorem complete_at (poly : Poly q) (wide : ∀ L, certSize L ≤ q (start L)) :
    Complete (target q) := by
  have code := embedding_at q wide
  refine ⟨Transfer.of_width (target_width q) poly,?_⟩
  intro G np
  have back := universal.2 G np
  exact ⟨fun fast => back.1 (Transfer.once code padding_poly fast),
    fun short => back.2 (small_of_lift code padding_poly short)⟩

theorem complete (poly : Poly q) (wide : ∀ n, n ≤ q n) :
    Complete (target q) :=
  complete_at poly fun L => Nat.le_trans (Nat.le_add_left _ L)
    (Nat.le_trans (room L) (wide _))

theorem all_widths :
    ∃ V : Family, InP V ∧ ∀ q : Nat → Nat, (∀ n, n ≤ q n) →
      Embeds language (fun n x => ∃ y : Word (q n), V (n+q n) (append x y))
        (fun n => certSize n + 1) :=
  ⟨verifier,verifier_in_p,embedding⟩

end PNP.Pure.Tape.Wide

#print axioms PNP.Pure.Tape.Wide.check_read
#print axioms PNP.Pure.Tape.Wide.verifier_in_p
#print axioms PNP.Pure.Tape.Wide.target_width
#print axioms PNP.Pure.Tape.Wide.complete_at
#print axioms PNP.Pure.Tape.Wide.complete
#print axioms PNP.Pure.Tape.Wide.all_widths
