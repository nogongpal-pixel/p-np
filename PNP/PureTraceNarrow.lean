import PNP.PureTraceTimed

/-!
# Exponential circuit size for exact records with logarithmic coordinates

The horizon defining Question remains 2^n. For the fixed polynomial-time
machine produced by the linear cap, n = 2^l and coordinate width d*l+1
are enough to force a lower bound of more than 2^l gates.
-/

namespace PNP.Pure.Tape.TraceBound

open PNP.Pure.Tape.Universal

variable {Q Γ : Type} {T : Nat → Nat}

theorem space_of_growth {n r R u : Nat} (width : r ≤ n)
    (enough : u + (n+n) + R + 5 + 1 ≤ 2^r) : Space R n r u := by
  have fit := Nat.le_trans (Nat.le_trans (Nat.le_succ _) enough) (endpoint_le r)
  have shorter := Nat.le_trans (Nat.le_add_right _ _) fit
  have first := Nat.le_trans (Nat.le_add_right _ _) shorter
  exact ⟨width,Nat.le_trans (Nat.le_add_left _ _) fit,
    Nat.le_trans (Nat.le_add_left _ _) shorter,Nat.le_trans (Nat.le_add_left _ _) first,
    Nat.le_trans (Nat.succ_le_succ
      (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
      (Nat.le_trans enough (endpoint_le r))⟩

theorem logarithmic_space (R : Nat) (poly : Poly T) :
    ∃ d H, 0 < d ∧ ∀ l, H ≤ l →
      Space R (2^l) (l*d) (T (2^l + 2^l)) := by
  have bound : Poly (fun n => T (n+n) + (n+n) + R + 5 + 1) :=
    .add (.add (.add (.add (poly.compose (.add .variableN .variableN))
      (.add .variableN .variableN)) (.constant R)) (.constant 5)) (.constant 1)
  obtain ⟨a,J,large⟩ := bound.eventual
  obtain ⟨K,early⟩ := Balance.eventual (Poly.variableN.mul (.constant (a+1)))
  refine ⟨a+1,J+K,Nat.zero_lt_succ _,?_⟩
  intro l late
  apply space_of_growth (early l (Nat.le_trans (Nat.le_add_left _ _) late))
  have first := Nat.le_trans (Nat.le_add_right _ _) late
  have long := Nat.le_trans first (Nat.le_of_succ_le (Catalogue.high_enough l))
  have enough := Nat.le_trans (large _ long)
    (Nat.pow_le_pow_right (Nat.pow_pos (Nat.zero_lt_succ 1)) (Nat.le_succ _))
  exact Nat.le_trans enough (Nat.le_of_eq (Vote.power_power _ _ _))

def CompactCone : Prop :=
  ∃ (Q Γ : Type) (M : Machine Q Γ) (R d H : Nat),
    Timely M ∧ Legal M R ∧ 0 < d ∧
    ∀ l, H ≤ l → headSize R ≤ 2^l ∧
      ∀ x : Word (2^l), Starts (code M R) x →
        Lower M R x (linear (2^l)) ∧
        ∀ p : Program (Pin (l*d)), Compact M x p → 2^l < p.size

theorem compact_cone (assumeHard : PolyCone linear) : CompactCone := by
  obtain ⟨Q,Γ,M,R,H,timely,legal,room,every⟩ := assumeHard
  obtain ⟨T,poly,halt⟩ := timely
  obtain ⟨d,J,positive,space⟩ := logarithmic_space R poly
  obtain ⟨K,enough⟩ := Balance.eventual (Poly.variableN.add .variableN)
  refine ⟨Q,Γ,M,R,d,H+K+J,⟨T,poly,halt⟩,legal,positive,?_⟩
  intro l late
  have both := Nat.le_trans (Nat.le_add_right _ _) late
  have size := Nat.le_trans both (Nat.le_of_succ_le (Catalogue.high_enough l))
  have len := Nat.le_trans (Nat.le_add_right _ _) size
  have time := enough _ (Nat.le_trans (Nat.le_add_left _ _) size)
  have basis := space l (Nat.le_trans (Nat.le_add_left _ _) late)
  refine ⟨Nat.le_trans room len,?_⟩
  intro x start
  have lower := every _ len x start
  refine ⟨lower,?_⟩
  intro p small
  exact Nat.lt_of_add_lt_add_right
    (numeric_lower legal time start lower basis (halt _ (fullInput x)) small)

theorem compact_if_quick (quick : InP Question) : CompactCone :=
  compact_cone (timed_linear quick)

theorem compact_if_collapse (cert : SecondLevel Question) (eq : PeqNP) : CompactCone :=
  compact_if_quick (collapse eq cert)

end PNP.Pure.Tape.TraceBound

#print axioms PNP.Pure.Tape.TraceBound.space_of_growth
#print axioms PNP.Pure.Tape.TraceBound.logarithmic_space
#print axioms PNP.Pure.Tape.TraceBound.compact_cone
#print axioms PNP.Pure.Tape.TraceBound.compact_if_quick
#print axioms PNP.Pure.Tape.TraceBound.compact_if_collapse
