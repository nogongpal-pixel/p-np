import PNP.PureExPadDivision
import PNP.PureExPadDouble

/-!
# Accounting for every complete group

After processing i ordinary input cells, a control state r and an
integer q satisfy i = d*q+r with r < d. The prepared length is n+2^q.
The cost invariant charges i+2^q units at a common price depending
only on a bound for the full prepared length.
-/

namespace PNP.Pure.Tape.Pad.ExPad

open PNP.Pure.Tape.Pad.Prefix

variable {Q Γ : Type} {d n : Nat}

theorem double_length (n q : Nat) : n+2^q+2^q = n+2^(q+1) :=
  (Nat.add_assoc _ _ _).trans (congrArg (fun w => n+w) (Nat.mul_two _).symm)

variable (M : Machine Q Γ) (mark : Option Bool → Γ) (hd : 0 < d) (x : Word n)

theorem process :
    ∀ i, i ≤ n → ∃ (q : Nat) (r : Fin d), i = d*q+r.val ∧
      ∀ m, n+2^q ≤ m →
        Walk (wrapper M mark hd) (.inspect (beginIndex hd)) 0 (layout M mark x (n+1) 0 n (n+1))
          (.inspect r) 0 (layout M mark x (n+2^q) i n (n+2^q)) (price m * (i+2^q))
  | 0, _ => ⟨0,beginIndex hd,rfl,fun _ _ => (Walk.same _ _ _ _).weaken (Nat.zero_le _)⟩
  | i+1, hi => by
    obtain ⟨q,r,eq,prev⟩ := process i (Nat.le_of_succ_le hi)
    rcases Nat.lt_or_eq_of_le r.isLt with more | full
    · refine ⟨q,⟨r.val+1,more⟩,congrArg Nat.succ eq,?_⟩
      intro m bound
      have visit := read_short M mark hd x i (2^q) m r more hi bound
      exact ((prev m bound).follow visit).weaken (Nat.le_of_eq (price_next _ _ _))
    · refine ⟨q+1,beginIndex hd,advance_count eq full,?_⟩
      intro m bound
      have room := Nat.le_trans (Nat.le_of_eq (double_length n q)) bound
      have old := Nat.le_trans (Nat.le_add_right _ _) room
      have visit := read_full M mark hd x i (2^q) m r full hi room
      have step := (prev m old).follow visit
      rw [double_length,price_double,← Nat.mul_two (2^q)] at step
      exact step

theorem whole_input :
    ∃ r : Fin d,
      Walk (wrapper M mark hd) (.inspect (beginIndex hd)) 0 (layout M mark x (n+1) 0 n (n+1))
        (.inspect r) 0 (layout M mark x (n+2^(n/d)) n n (n+2^(n/d)))
        (price (n+2^(n/d)) * (n+2^(n/d))) := by
  obtain ⟨q,r,eq,walk⟩ := process M mark hd x n (Nat.le_refl _)
  rw [div_count r.isLt eq]
  exact ⟨r,walk _ (Nat.le_refl _)⟩

theorem prelude :
    Walk (wrapper M mark hd) .boot 0 (freshTape M mark x)
      (.run M.start) 0 (layout M mark x (n+2^(n/d)) n n (n+2^(n/d)))
      (budget (n+2^(n/d))) := by
  obtain ⟨r,walk⟩ := whole_input M mark hd x
  have start := (boot M mark hd x).follow (install M mark hd x)
  have finish := walk.follow (launch M mark hd x (n+2^(n/d)) r)
  have le := tour_mono (Nat.le_add_right n (2^(n/d)))
  exact (start.follow finish).weaken
    (Nat.add_le_add (Nat.add_le_add_left le 1) (Nat.add_le_add_left le _))

theorem built :
    ∃ k, k ≤ budget (n+2^(n/d)) ∧
      Shadow Mode.run Symbol.value
        (march (wrapper M mark hd) ((wrapper M mark hd).load x) k)
        (seed M mark x (n+2^(n/d))) := by
  obtain ⟨k,le,hit⟩ := (prelude M mark hd x).begin (loaded M mark hd x)
  exact ⟨k,le,hit.1,hit.2.1,fun j => (congrArg Symbol.value (hit.2.2 j)).trans
    (payload M mark x (n+2^(n/d)) n n (n+2^(n/d)) j)⟩

end PNP.Pure.Tape.Pad.ExPad

#print axioms PNP.Pure.Tape.Pad.ExPad.double_length
#print axioms PNP.Pure.Tape.Pad.ExPad.process
#print axioms PNP.Pure.Tape.Pad.ExPad.whole_input
#print axioms PNP.Pure.Tape.Pad.ExPad.prelude
#print axioms PNP.Pure.Tape.Pad.ExPad.built
