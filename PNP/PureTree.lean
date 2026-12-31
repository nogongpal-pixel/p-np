import PNP.PureTreeWidths

/-!
# One complete family with the same verifier at all wide lengths

Completeness uses a linear-width witness to establish NP membership.
The alternative width function itself is not assumed computable.
-/

namespace PNP.Pure.Tape.Tree

open PNP.Pure.Tape.Lift PNP.Pure.Tape.Universal

variable {q : Nat → Nat}

theorem target_complete (room : Enough q) : Complete (target q) := by
  have linear : Window.AtWidth (target q) id :=
    ⟨verifier,verifier_in_p,fun n x => (agree room n x).symm⟩
  have code := embedding_at q (fun L =>
    Nat.le_of_not_lt fun lt => Nat.not_lt_of_ge
      (room (Wide.start L) L (Nat.le_refl _)) (Nat.add_lt_add_left lt _))
  refine ⟨Transfer.of_width linear Poly.variableN,?_⟩
  intro G np
  have back := universal.2 G np
  exact ⟨fun fast => back.1 (Transfer.once code Wide.padding_poly fast),
    fun short => back.2 (small_of_lift code Wide.padding_poly short)⟩

theorem complete : Complete F :=
  target_complete (q := id) (enough fun n => Nat.le_refl n)

theorem embeds : Embeds language F Wide.padding :=
  embedding id (fun n => Nat.le_refl n)

theorem complete_all (q : Nat → Nat) (wide : ∀ n, n ≤ q n) : Complete (target q) :=
  target_complete (enough wide)

theorem fixed :
    ∃ G V : Family, Complete G ∧ InP V ∧ Embeds language G Wide.padding ∧
      ∀ q : Nat → Nat, (∀ n, n ≤ q n) → ∀ n (x : Word n),
        G n x ↔ ∃ y : Word (q n), V (n+q n) (append x y) :=
  ⟨F,verifier,complete,verifier_in_p,embeds,all_widths⟩

end PNP.Pure.Tape.Tree

#print axioms PNP.Pure.Tape.Tree.target_complete
#print axioms PNP.Pure.Tape.Tree.complete
#print axioms PNP.Pure.Tape.Tree.embeds
#print axioms PNP.Pure.Tape.Tree.complete_all
#print axioms PNP.Pure.Tape.Tree.fixed
