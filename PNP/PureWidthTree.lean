import PNP.PureWidthDichotomy
import PNP.PureTree
import PNP.PurePrune
import PNP.PureUniversalSlice

/-!
# One complete pruned language, one machine and one finite criterion

The width may be uncomputable. The tests compare the results at
each individual width. NP membership uses a single polynomial width.
-/

namespace PNP.Pure.Tape.Width

open Universal Window Roster

variable {F V : Family} {q p : Nat → Nat} {r s : Frame} {e d b c : Nat}

open Pruning

theorem pruned_target : AllLengths Tree.F := by
  refine ⟨Tree.verifier,Tree.verifier_in_p,?_⟩
  intro n x m ge
  obtain ⟨a,rfl⟩ := Nat.le.dest ge
  exact Tree.all_widths (fun j => j+a) (fun _ => Nat.le_add_right _ _) n x

theorem pruned : Pruned Tree.F := pruned_target.necessary.2

theorem two_lengths : TwoLengths Tree.F := two_lengths_iff.mpr pruned_target

def Roomy (q : Nat → Nat) := ∀ n, n ≤ 3*q n+2

theorem roomy (high : Large q) : Roomy q := by
  intro n
  have one : 1 * q n ≤ 3 * q n := Nat.mul_le_mul_right _ (by decide)
  rw [Nat.one_mul] at one
  exact Nat.le_trans (high n) (Nat.le_trans one (Nat.le_add_right _ _))

theorem fixed_tests :
    ∃ (Q Γ : Type) (M : Machine Q Γ) (r : Frame), Window.Within M r ∧
      M.Decides r.time Tree.verifier ∧
      ∀ q, Roomy q → Slice.Shows M r q Tree.F ∧ (∀ b, NFit r q b Tree.F) := by
  obtain ⟨Q,Γ,M,t,pt,ok⟩ := Tree.verifier_in_p
  let r : Frame := ⟨M.states.length + M.symbols.length,t,pt⟩
  have fit : Window.Within M r := ⟨Nat.le_add_right _ _,Nat.le_add_left _ _⟩
  refine ⟨Q,Γ,M,r,fit,ok,?_⟩
  intro q high
  have shows : Slice.Shows M r q Tree.F :=
    Slice.shows_of_decides ok (Tree.agree (Tree.enough_third high))
  exact ⟨shows,fun b => ⟨Q,Γ,M,fit,fun n _ x => (ok n x).1,
    fun n _ x => (shows n x).trans (Slice.language_iff M r q n x)⟩⟩

theorem same_bit {a b : Bool} (iff : a = true ↔ b = true) : a = b := by
  cases a
  · exact (Bool.eq_false_iff.mpr fun hit => Bool.false_ne_true (iff.mpr hit)).symm
  · exact (iff.mp rfl).symm

theorem same_observations {Q Γ : Type} {M : Machine Q Γ}
    (one : Slice.Shows M r q F) (two : Slice.Shows M r p F) (d b : Nat) :
    Slice.miss M r q d b = Slice.miss M r p d b ∧
    Slice.clash M r q d b = Slice.clash M r p d b :=
  ⟨same_bit ((one.miss_iff d b).trans (two.miss_iff d b).symm),
    same_bit ((one.clash_iff d b).trans (two.clash_iff d b).symm)⟩

theorem simultaneous_tests :
    ∃ (Q Γ : Type) (M : Machine Q Γ) (r : Frame),
      Window.Within M r ∧ M.Decides r.time Tree.verifier ∧
      ∀ q, Roomy q →
        Slice.Shows M r q Tree.F ∧
        (∀ b, NFit r q b Tree.F) ∧
        (∀ d b, Slice.miss M r q d b = Slice.miss M r id d b ∧
          Slice.clash M r q d b = Slice.clash M r id d b) ∧
        (¬PeqNP ↔ ∀ d, ¬∀ b, Slice.clash M r q d b = false) := by
  obtain ⟨Q,Γ,M,r,fit,ok,fixed⟩ := fixed_tests
  have base := (fixed id (roomy fun _ => Nat.le_refl _)).1
  refine ⟨Q,Γ,M,r,fit,ok,?_⟩
  intro q high
  obtain ⟨view,ver⟩ := fixed q high
  exact ⟨view,ver,same_observations view base,
    witness_iff.trans (Tree.complete.hard.trans view.not_in_p_iff_clash_rows)⟩

end PNP.Pure.Tape.Width

#print axioms PNP.Pure.Tape.Width.pruned_target
#print axioms PNP.Pure.Tape.Width.pruned
#print axioms PNP.Pure.Tape.Width.two_lengths
#print axioms PNP.Pure.Tape.Width.roomy
#print axioms PNP.Pure.Tape.Width.fixed_tests
#print axioms PNP.Pure.Tape.Width.same_bit
#print axioms PNP.Pure.Tape.Width.same_observations
#print axioms PNP.Pure.Tape.Width.simultaneous_tests
