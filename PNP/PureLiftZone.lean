import PNP.PureLiftRule
import PNP.PureJourney

/-!
# Invariants of the unprocessed interval

The left border can carry a single return marker in its processed
prefix. Removing a letter at either end changes the interval and
preserves both the origin flag and the work tape.
-/

namespace PNP.Pure.Tape.Lift

abbrev Stream := Nat → Bool

def clearFace : Nat → Kind := fun _ => .blank

def flag (i j : Nat) : Kind := if j = i then .mark else .blank

def repaint {Γ : Type} (a : Nat → Cell Γ) (i : Nat) (k : Kind) :=
  put a i (paint (a i) k)

structure Zone {Γ : Type} (u : Stream) (a : Nat → Cell Γ)
    (l r : Nat) (f : Nat → Kind) : Prop where
  past : ∀ j, j < l → (a j).2.1 = f j
  active : ∀ j, l ≤ j → j < r → (a j).2.1 = .raw (u j)
  beyond : ∀ j, r ≤ j → (a j).2.1 = .blank

def Preserves {Γ : Type} (a b : Nat → Cell Γ) :=
  ∀ j, (b j).1 = (a j).1 ∧ (b j).2.2 = (a j).2.2

variable {Γ : Type} {u : Stream} {a b c : Nat → Cell Γ} {l r i : Nat} {f : Nat → Kind}

theorem painted (a : Nat → Cell Γ) (i : Nat) (k : Kind) : Preserves a (repaint a i k) := by
  intro j
  by_cases here : j = i
  · subst j
    have eq : repaint a i k i = paint (a i) k := put_here _ _ _
    have first := congrArg Prod.fst eq
    have last := congrArg (fun s : Cell Γ => s.2.2) eq
    exact ⟨first, last⟩
  · have eq : repaint a i k j = a j := put_away _ _ here
    exact ⟨congrArg Prod.fst eq, congrArg (fun s : Cell Γ => s.2.2) eq⟩

theorem Preserves.chain (h : Preserves a b) (g : Preserves b c) : Preserves a c :=
  fun j => ⟨(g j).1.trans (h j).1, (g j).2.trans (h j).2⟩

theorem paint_kind (a : Nat → Cell Γ) (i : Nat) (k : Kind) : (repaint a i k i).2.1 = k :=
  congrArg (fun x : Cell Γ => x.2.1) (put_here _ _ _)

theorem unchanged (a : Nat → Cell Γ) (k : Kind) {j i : Nat} (ne : j ≠ i) :
    (repaint a i k j).2.1 = (a j).2.1 :=
  congrArg (fun x : Cell Γ => x.2.1) (put_away _ _ ne)

theorem Zone.mark (h : Zone u a l r clearFace) : Zone u a l r (flag l) :=
  ⟨fun j lt => (h.past j lt).trans (ite_eq_right (Nat.ne_of_lt lt)).symm,
    h.active, h.beyond⟩

theorem Zone.consume (h : Zone u a l r f) (lt : l < r) {k : Kind} (eq : f l = k) :
    Zone u (repaint a l k) (l+1) r f := by
  constructor
  · intro j hj
    exact (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj)).elim
      (fun prev => (unchanged a k (Nat.ne_of_lt prev)).trans (h.past j prev))
      (fun same => by subst j; exact (paint_kind a l k).trans eq.symm)
  · intro j ge below
    exact (unchanged a k (Nat.ne_of_gt ge)).trans (h.active j (Nat.le_of_succ_le ge) below)
  · intro j ge
    exact (unchanged a k (Nat.ne_of_gt (Nat.lt_of_lt_of_le lt ge))).trans (h.beyond j ge)

theorem Zone.pop (h : Zone u a l (r+1) f) (le : l ≤ r) :
    Zone u (repaint a r .blank) l r f := by
  constructor
  · intro j hj
    exact (unchanged a .blank (Nat.ne_of_lt (Nat.lt_of_lt_of_le hj le))).trans (h.past j hj)
  · intro j lo hi
    exact (unchanged a .blank (Nat.ne_of_lt hi)).trans (h.active j lo (Nat.lt_succ_of_lt hi))
  · intro j ge
    exact (Nat.lt_or_eq_of_le ge).elim
      (fun gt => (unchanged a .blank (Nat.ne_of_gt gt)).trans (h.beyond j gt))
      (fun same => by subst j; exact paint_kind _ _ _)

end PNP.Pure.Tape.Lift

#print axioms PNP.Pure.Tape.Lift.painted
#print axioms PNP.Pure.Tape.Lift.Zone.consume
#print axioms PNP.Pure.Tape.Lift.Zone.pop
