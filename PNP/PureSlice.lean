import PNP.PureSliceClash

/-!
# Lower-bound tests for one fixed NP language

Use `presentation` once, or `shows_of_decides` for a specified verifier.
The pointwise tests depend only on the target labels. The unrestricted
negative assertion is `Shows.not_in_p_iff`. Its finite witnesses remain
under double negation. The positive assertion `Hits` is equivalent to
actual finite failures, terminal collisions and the common-pair test.
All implications retain the same target. No successful obstruction for
any particular target is asserted here.
-/

namespace PNP.Pure.Tape.Slice

open PNP.Pure.Tape.Window

variable {Q Γ S Δ : Type} {F : Family} {M : Machine Q Γ} {N : Machine S Δ}
  {r t : Frame} {q p : Nat → Nat}

theorem presentation (np : InNP F) :
    ∃ (Q Γ : Type) (M : Machine Q Γ) (r : Frame) (q : Nat → Nat),
      Poly q ∧ Window.Within M r ∧ Uniform.Stops M r.time ∧ Shows M r q F := by
  obtain ⟨V,len,verifier,poly,spec⟩ := np
  obtain ⟨Q,Γ,A,time,bound,dec⟩ := verifier
  let frame : Frame := ⟨A.states.length+A.symbols.length,time,bound⟩
  exact ⟨Q,Γ,A,frame,len,poly,⟨Nat.le_add_right _ _,Nat.le_add_left _ _⟩,
    fun n x => (dec n x).1,shows_of_decides (r := frame) dec spec⟩

theorem Shows.miss_eq (h : Shows M r q F) (g : Shows N t p F) (d b : Nat) :
    miss M r q d b = miss N t p d b :=
  bool_agree ((h.miss_iff d b).trans (g.miss_iff d b).symm)

theorem Shows.clash_eq (h : Shows M r q F) (g : Shows N t p F) (d b : Nat) :
    clash M r q d b = clash N t p d b :=
  bool_agree ((h.clash_iff d b).trans (g.clash_iff d b).symm)

theorem hits_iff_finite (M : Machine Q Γ) (r : Frame) (q : Nat → Nat) :
    (∀ d, ∃ b, miss M r q d b = true) ↔
      ∀ trials : List Uniform.Trial, ∃ b, ∀ t ∈ trials, Uniform.Fails (language M r q) t b :=
  (shows M r q).hits_iff_finite

theorem hits_iff_terminal (M : Machine Q Γ) (r : Frame) (q : Nat → Nat) :
    (∀ d, ∃ b, miss M r q d b = true) ↔
      ∀ {S Δ : Type} (N : Machine S Δ) (p : Nat → Nat), Poly p →
        Uniform.Stops N p → Uniform.Ambiguous (language M r q) N p :=
  (shows M r q).hits_iff_terminal

theorem hits_iff_common (M : Machine Q Γ) (r : Frame) (q : Nat → Nat) :
    (∀ d, ∃ b, miss M r q d b = true) ↔
      ∀ trials : List Uniform.Trial, ∀ k, PairFor (language M r q) trials k :=
  (shows M r q).hits_iff_common

theorem clash_iff (M : Machine Q Γ) (r : Frame) (q : Nat → Nat) (d b : Nat) :
    clash M r q d b = true ↔ ThroughAt (language M r q) d d b :=
  (shows M r q).clash_iff d b

theorem Shows.not_in_p_iff_clash_rows (h : Shows M r q F) :
    ¬ InP F ↔ ∀ d, ¬ ∀ b, clash M r q d b = false :=
  h.not_in_p_iff_clash.trans
    ⟨fun dn d all => dn d fun w => w.elim fun b hit => Bool.eq_false_iff.mp (all b) hit,
     fun none d no => none d fun b => Bool.eq_false_iff.mpr fun hit => no ⟨b,hit⟩⟩

theorem not_in_p_iff_clash (M : Machine Q Γ) (r : Frame) (q : Nat → Nat) :
    ¬ InP (language M r q) ↔ ∀ d, ¬ ¬ ∃ b, clash M r q d b = true :=
  (shows M r q).not_in_p_iff_clash

end PNP.Pure.Tape.Slice

#print axioms PNP.Pure.Tape.Slice.presentation
#print axioms PNP.Pure.Tape.Slice.Shows.miss_eq
#print axioms PNP.Pure.Tape.Slice.Shows.clash_eq
#print axioms PNP.Pure.Tape.Slice.hits_iff_finite
#print axioms PNP.Pure.Tape.Slice.hits_iff_terminal
#print axioms PNP.Pure.Tape.Slice.hits_iff_common
#print axioms PNP.Pure.Tape.Slice.clash_iff
#print axioms PNP.Pure.Tape.Slice.Shows.not_in_p_iff_clash_rows
#print axioms PNP.Pure.Tape.Slice.not_in_p_iff_clash
