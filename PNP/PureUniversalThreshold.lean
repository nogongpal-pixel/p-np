import PNP.PureUniversal

/-!
# Every sufficiently large verifier budget tests the same separation

Once the verifier budget covers a fixed complete language of the
specified width, a common deterministic budget for every window
would contradict hardness of that language.
-/

namespace PNP.Pure.Tape.Universal

open Window

variable {F : Family} {q : Nat → Nat} {e : Nat}

def Fails (e : Nat) (q : Nat → Nat) :=
  ¬ ∃ d, ∀ b, failsAt (budget e) q (budget d) b = false

theorem complete_gap (u : Complete F) (len : Poly q) (all : ∀ b, NFit (budget e) q b F) :
    ¬PeqNP ↔ Fails e q := by
  constructor
  · intro hard easy
    obtain ⟨d,passes⟩ := easy
    have no : ¬InP F := fun h => hard (u.equality.mpr h)
    exact Transfer.missed u.1 no (s := budget d)
      fun b => (passing_iff _ _ _ _).mp (passes b) F (all b)
  · intro gap eq
    exact gap (Transfer.budget_bound eq _ len)

theorem threshold (u : Complete F) (w : AtWidth F q) (len : Poly q) :
    ∃ c, ∀ e, c ≤ e → (∀ b, NFit (budget e) q b F) ∧ (¬PeqNP ↔ Fails e q) := by
  obtain ⟨r,fit⟩ := global_width w
  obtain ⟨c,le⟩ := Window.covered r
  refine ⟨c,fun e h => ?_⟩
  have all := fun b => ((fit b).weaken len le).weaken len (bigger h)
  exact ⟨all,complete_gap u len all⟩

theorem fixed_width :
    ∃ c, ∀ e, c ≤ e → (∀ b, NFit (budget e) certSize b language) ∧
      (¬PeqNP ↔ Fails e certSize) :=
  threshold universal language_width certSize_poly

theorem fixed_linear :
    ∃ F c, Complete F ∧ Transfer.Target F ∧
      ∀ e, c ≤ e → (∀ b, NFit (budget e) (fun n => n) b F) ∧
        Bounds.PartialGap (budget e) (fun n => n) ∧ (¬PeqNP ↔ Fails e (fun n => n)) := by
  obtain ⟨F,u,t,_⟩ := increasing_complete
  obtain ⟨c,all⟩ := threshold u t.1 Poly.variableN
  exact ⟨F,c,u,t,fun e h => ⟨(all e h).1,Bounds.realized t.2.2 (all e h).1,(all e h).2⟩⟩

theorem simultaneous :
    ∃ c, ∀ e, c ≤ e → (¬PeqNP ↔ Fails e certSize) ∧
      (¬PeqNP ↔ Fails e (fun n => n)) := by
  obtain ⟨i,first⟩ := fixed_width
  obtain ⟨_,j,_,_,second⟩ := fixed_linear
  exact ⟨i+j,fun e high =>
    ⟨(first e (Nat.le_trans (Nat.le_add_right _ _) high)).2,
     (second e (Nat.le_trans (Nat.le_add_left _ _) high)).2.2⟩⟩

end PNP.Pure.Tape.Universal

#print axioms PNP.Pure.Tape.Universal.complete_gap
#print axioms PNP.Pure.Tape.Universal.threshold
#print axioms PNP.Pure.Tape.Universal.fixed_width
#print axioms PNP.Pure.Tape.Universal.fixed_linear
#print axioms PNP.Pure.Tape.Universal.simultaneous
