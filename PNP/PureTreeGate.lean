import PNP.PureTreeData

/-!
# The last tag bounds all reads of the guard

Every tag inspected by the guard is strictly before Wide.start L.
Once the guard holds, appending arbitrary bits preserves it, and
the guarded verifier reduces to the original universal check.
-/

namespace PNP.Pure.Tape.Tree

open PNP.Pure.Tape.Lift PNP.Pure.Tape.Universal

variable {n m L J : Nat} {x : Word n} {y : Word m}

theorem Gate.bound (g : Gate x L) : Wide.start L ≤ n := by
  have inside : 3*(L+certSize L)+2 < n := by
    apply Nat.lt_of_not_ge
    intro ge
    have off : stream x (3*(L+certSize L)+2) = false := dite_eq_right (Nat.not_lt_of_ge ge)
    exact Bool.false_ne_true (off.symm.trans g.2)
  exact inside

theorem Gate.room (g : Gate x L) : L+certSize L ≤ n :=
  Nat.le_trans (Wide.room L) g.bound

theorem Gate.index (g : Gate x L) : L ≤ n :=
  Nat.le_trans (Nat.le_add_right _ _) g.room

theorem Gate.unique (g : Gate x L) (h : Gate x J) : L = J :=
  Wide.gap_unique g.1 h.1

theorem Gate.transfer (g : Gate x L)
    (same : ∀ i, i < Wide.start L → stream x i = stream y i) : Gate y L := by
  have tags : ∀ j, j ≤ L+certSize L → stream x (3*j+2) = stream y (3*j+2) :=
    fun _ le => same _ (full_tag (Nat.le_refl _) (Nat.lt_succ_of_le le))
  have le := Nat.le_add_right L (certSize L)
  exact ⟨⟨(tags L le).symm.trans g.1.1,
    fun j hj => (tags j (Nat.le_trans (Nat.le_of_lt hj) le)).symm.trans (g.1.2 j hj)⟩,
    (tags _ (Nat.le_refl _)).symm.trans g.2⟩

theorem Gate.extend (g : Gate x L) (y : Word m) : Gate (append x y) L :=
  g.transfer fun _ hi => (stream_left x y (Nat.lt_of_lt_of_le hi g.bound)).symm

theorem Gate.active (g : Gate x L) : verifier n x ↔ Wide.verifier n x :=
  ⟨fun run => run _ g.index g,fun yes _ _ _ => yes⟩

theorem Gate.checked (g : Gate x L) :
    verifier n x ↔ check (L+certSize L) (Wide.view x L (L+certSize L)) :=
  g.active.trans (Wide.verifier_iff g.1 g.room)

theorem joined_gate (x : Word L) (y : Word m) : Gate (Wide.joined x y) L := by
  have tags := Wide.fields x y (i := L + certSize L) (Nat.lt_succ_self _)
  have eq : symbol x (L+certSize L) = hole :=
    dite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right _ _))
  rw [eq] at tags
  exact ⟨Wide.joined_gap x y,tags.2⟩

theorem embedding_at (q : Nat → Nat) (wide : ∀ L, certSize L ≤ q (Wide.start L)) :
    Embeds language (target q) Wide.padding := by
  intro L x
  refine (Wide.embedding_at q wide L x).trans ?_
  constructor
  · rintro ⟨y,yes⟩
    exact ⟨y,(joined_gate x y).active.mpr yes⟩
  · rintro ⟨y,yes⟩
    exact ⟨y,(joined_gate x y).active.mp yes⟩

theorem embedding (q : Nat → Nat) (wide : ∀ n, n ≤ q n) :
    Embeds language (target q) Wide.padding :=
  embedding_at q fun L => Nat.le_trans (Nat.le_add_left _ L)
    (Nat.le_trans (Wide.room L) (wide _))

end PNP.Pure.Tape.Tree

#print axioms PNP.Pure.Tape.Tree.Gate.bound
#print axioms PNP.Pure.Tape.Tree.Gate.room
#print axioms PNP.Pure.Tape.Tree.Gate.index
#print axioms PNP.Pure.Tape.Tree.Gate.unique
#print axioms PNP.Pure.Tape.Tree.Gate.transfer
#print axioms PNP.Pure.Tape.Tree.Gate.extend
#print axioms PNP.Pure.Tape.Tree.Gate.active
#print axioms PNP.Pure.Tape.Tree.Gate.checked
#print axioms PNP.Pure.Tape.Tree.joined_gate
#print axioms PNP.Pure.Tape.Tree.embedding_at
#print axioms PNP.Pure.Tape.Tree.embedding
