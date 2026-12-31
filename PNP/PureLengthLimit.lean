import PNP.PureLengthCode
import PNP.PureSameLimit

/-!
# The order of the observation budget and certificate width

Even with the very same verifier, after a budget is given one can
choose a polynomial width whose projection is in P and admits the
full same-length collision and error bounds. Every single projection
in P eventually has no collision, even at different lengths.
-/

namespace PNP.Pure.Tape.LengthCode

open DiagonalTime.Clash Slice Window

theorem varying_width (d : Nat) :
    ∃ q, Poly q ∧ InP (family q) ∧
      ∃ H, Poly H ∧ ∀ k, Suffixes (family q) d k (H k) ∧
        ∀ m, Many (family q) d k (H k+m) (2^m) ∧
          ∀ g : Word (H k+m) → Bool, Reads d k g → Mistakes (family q) g (2^m) := by
  obtain ⟨G, fast, H, hp, many⟩ := DiagonalTime.same_limit d
  obtain ⟨q, len, change⟩ := represents (p_subset_np fast)
  have p : InP (family q) := Branch.transfer fast (fun n x => (change n x).symm)
  refine ⟨q, len, p, H, hp, ?_⟩
  intro k
  have suffixes : Suffixes (family q) d k (H k) := by
    intro m w
    obtain ⟨u, v, ⟨yes, no, rest⟩, sub⟩ := (many k).1 m w
    exact ⟨u, v, ⟨(change _ _).mp yes, fun hit => no ((change _ _).mpr hit), rest⟩, sub⟩
  exact ⟨suffixes, fun m =>
    ⟨suffixes.count (family_np len) m, fun _ read => suffixes.errors read⟩⟩

theorem fixed_width {q : Nat → Nat} (p : InP (family q)) :
    ∃ b, ∀ d, b ≤ d → ∀ k, ¬PairThrough (family q) d k := by
  obtain ⟨Q, Γ, M, T, clock, dec⟩ := p
  let t : Uniform.Trial := ⟨Q, Γ, M, T, clock⟩
  obtain ⟨b, more⟩ := Window.covered (trialFrame t)
  have small := trial_size t
  have fit : Window.Within M (budget b) :=
    ⟨Nat.le_trans small.1 more.1, Nat.le_trans small.2 more.1⟩
  have read : ∀ n (x : Word n), family q n x ↔ M.result x ((budget b).time n) = true :=
    fun n x => (dec n x).2.trans
      (bit_congr (congrArg M.accept (M.stable x (dec n x).1 (more.2 n))).symm)
  refine ⟨b, ?_⟩
  rintro d le k ⟨n, m, x, y, yes, no, _, all⟩
  have state := all b le M fit
  exact no ((read m y).mpr ((congrArg M.accept state).symm.trans ((read n x).mp yes)))

theorem fixed_gap : Window.Witness ↔
    ∃ q, Poly q ∧ ∀ d k, ¬¬PairThrough (family q) d k := by
  refine outside_iff.trans ?_
  constructor
  · rintro ⟨q, len, hard⟩
    obtain ⟨_, _, _, _, _, _, _, _, shown⟩ := presentation (family_np len)
    exact ⟨q, len, shown.not_in_p_iff_through.mp hard⟩
  · rintro ⟨q, len, all⟩
    refine ⟨q, len, ?_⟩
    intro p
    obtain ⟨b, bad⟩ := fixed_width p
    exact all b 0 (bad b (Nat.le_refl _) 0)

end PNP.Pure.Tape.LengthCode

#print axioms PNP.Pure.Tape.LengthCode.varying_width
#print axioms PNP.Pure.Tape.LengthCode.fixed_width
#print axioms PNP.Pure.Tape.LengthCode.fixed_gap
