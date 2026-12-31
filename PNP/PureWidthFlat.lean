import PNP.PureWidthProfile

/-!
# Bounds with and without a uniform additive constant

Each constant width has a window-independent upper bound for
a fixed verifier frame. The frame can be kept fixed while the
required decider budgets diverge with the constants.
-/

namespace PNP.Pure.Tape.Width

open Universal Window Roster

variable {F V : Family} {q p : Nat → Nat} {r s : Frame} {e d b c : Nat}

def Easy (q : Nat → Nat) := ∀ F, AtWidth F q → InP F

def Pass (r : Frame) (q : Nat → Nat) (d : Nat) :=
  ∀ b, failsAt r q (budget d) b = false

theorem pool (ok : Easy q) (es : List Entry) (r : Frame) :
    ∃ s, Transfer.Covers es r q s := by
  induction es with
  | nil =>
    refine ⟨budget 0,?_⟩
    intro v mem
    cases mem
  | cons e es ih =>
    obtain ⟨s,first⟩ := global_d (ok _ (Transfer.shown_width e r q))
    obtain ⟨t,rest⟩ := ih
    refine ⟨Window.join s t,?_⟩
    intro w mem b
    cases mem with
    | head => exact (first b).weaken (inc_left s t)
    | tail _ h => exact (rest w h b).weaken (inc_right s t)

theorem easy_bound (ok : Easy q) (r : Frame) : ∃ d, Pass r q d := by
  obtain ⟨s,all⟩ := pool ok (entries r.cap) r
  obtain ⟨d,le⟩ := Window.covered s
  exact ⟨d,(dominates_iff _ _ _).mp fun b F fit =>
    ((Transfer.dominates all) b F fit).weaken le⟩

theorem flat_easy (small : Flat q) : Easy q :=
  fun _ => (flat_width small).mp

theorem constant_bound (r : Frame) (c : Nat) : ∃ d, Pass r (fun _ => c) d :=
  easy_bound (flat_easy ⟨c,fun _ => rfl⟩) r

theorem Pass.more (h : Pass r q d) (le : d ≤ e) : Pass r q e :=
  (dominates_iff _ _ _).mp fun b F fit =>
    (((dominates_iff _ _ _).mpr h) b F fit).weaken (bigger le)

theorem bounded_constants (r : Frame) (c : Nat) :
    ∃ d, ∀ i, i ≤ c → Pass r (fun _ => i) d := by
  induction c with
  | zero =>
    obtain ⟨d,h⟩ := constant_bound r 0
    exact ⟨d,fun _ le => (Nat.eq_zero_of_le_zero le).symm ▸ h⟩
  | succ c ih =>
    obtain ⟨d,all⟩ := ih
    obtain ⟨e,last⟩ := constant_bound r (c+1)
    refine ⟨d+e,fun i le => ?_⟩
    rcases Nat.lt_or_eq_of_le le with lt | eq
    · exact (all i (Nat.le_of_lt_succ lt)).more (Nat.le_add_right _ _)
    · subst i
      exact last.more (Nat.le_add_left _ _)

theorem diverges : ∃ e, ∀ d, ∀ L, DiagonalTime.need d ≤ L →
    ∀ j, Pass (budget e) (fun _ => certSize L) j → d < j := by
  obtain ⟨e,all⟩ := DiagonalTime.constant_tail
  refine ⟨e,fun d L le j ok => Nat.lt_of_not_ge fun less => ?_⟩
  exact Bool.eq_false_iff.mp ((ok.more less) (DiagonalTime.start d))
    (all d L le _ (Nat.le_refl _))

theorem order_matters : ∃ e,
    (∀ c, ∃ d, Pass (budget e) (fun _ => c) d) ∧
    (∀ d, ∃ c, InP (DiagonalTime.project (fun _ => c)) ∧
      ∀ b, DiagonalTime.start d ≤ b →
        NFit (budget e) (fun _ => c) b (DiagonalTime.project (fun _ => c)) ∧
        ¬DFit (budget d) b (DiagonalTime.project (fun _ => c))) := by
  obtain ⟨e,all⟩ := DiagonalTime.one_budget
  refine ⟨e,constant_bound _,fun d => ?_⟩
  let c := certSize (DiagonalTime.need d)
  exact ⟨c,(Constant.at_constant c).mp (DiagonalTime.at_width _),
    fun b low => ⟨all _ (.constant c) b,DiagonalTime.misses low (Nat.le_refl _) rfl⟩⟩

end PNP.Pure.Tape.Width

#print axioms PNP.Pure.Tape.Width.pool
#print axioms PNP.Pure.Tape.Width.easy_bound
#print axioms PNP.Pure.Tape.Width.flat_easy
#print axioms PNP.Pure.Tape.Width.constant_bound
#print axioms PNP.Pure.Tape.Width.Pass.more
#print axioms PNP.Pure.Tape.Width.bounded_constants
#print axioms PNP.Pure.Tape.Width.diverges
#print axioms PNP.Pure.Tape.Width.order_matters
