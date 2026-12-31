import PNP.PurePeakChoice
import PNP.PureAssertion

/-!
# Polynomial blocks under an assumed equality of language classes

The inner test can always be negated. A universal condition is
recovered from the failure of an existential test using only
decidability of membership in the inner language.
-/

namespace PNP.Pure.Tape.Peak

open TraceBound Universal Lift

variable {N n m s t i j k a b : Nat}

variable {F : Family} {q : Nat → Nat}


def exBlock (q : Nat → Nat) (V : Family) : Family :=
  fun n x => ∃ u : Word (q n), V _ (append x u)

def allBlock (q : Nat → Nat) (V : Family) : Family :=
  fun n x => ∀ u : Word (q n), V _ (append x u)

theorem alternatives (np : InNP F) (x : Word n) : F n x ∨ ¬F n x := by
  obtain ⟨g,label⟩ := verifier_labels np n
  cases Bool.decEq (g x) true with
  | isTrue h => exact .inl ((label x).mpr h)
  | isFalse h => exact .inr fun yes => h ((label x).mp yes)

theorem equivalent {G : Family} (fast : InP F)
    (proof : ∀ n (x : Word n), G n x ↔ F n x) : InP G := by
  obtain ⟨Q,Γ,A,t,pt,ok⟩ := fast
  exact ⟨Q,Γ,A,t,pt,fun n x => ⟨(ok _ x).1,(proof n x).trans (ok n x).2⟩⟩

theorem exBlock_np (poly : Poly q) (fast : InP F) : InNP (exBlock q F) :=
  ⟨F,q,fast,poly,fun _ _ => Iff.rfl⟩

theorem exBlock_p (eq : PeqNP) (poly : Poly q) (fast : InP F) : InP (exBlock q F) :=
  (eq _).mpr (exBlock_np poly fast)

theorem allBlock_p (eq : PeqNP) (poly : Poly q) (fast : InP F) : InP (allBlock q F) := by
  apply equivalent (complement_p (exBlock_p eq poly (complement_p fast)))
  intro n x
  constructor
  · rintro every ⟨y,bad⟩
    exact bad (every y)
  · intro no y
    exact (alternatives (p_subset_np fast) (append x y)).elim id
      fun bad => (no ⟨y,bad⟩).elim

theorem three_blocks (eq : PeqNP) (p u r : Nat → Nat) (hp : Poly p) (hu : Poly u)
    (hr : Poly r) (fast : InP F) :
    InP (exBlock p (allBlock u (exBlock r F))) :=
  exBlock_p eq hp (allBlock_p eq hu (exBlock_p eq hr fast))

end PNP.Pure.Tape.Peak

#print axioms PNP.Pure.Tape.Peak.alternatives
#print axioms PNP.Pure.Tape.Peak.equivalent
#print axioms PNP.Pure.Tape.Peak.exBlock_np
#print axioms PNP.Pure.Tape.Peak.exBlock_p
#print axioms PNP.Pure.Tape.Peak.allBlock_p
#print axioms PNP.Pure.Tape.Peak.three_blocks
