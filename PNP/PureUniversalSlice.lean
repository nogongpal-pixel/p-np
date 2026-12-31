import PNP.PureUniversalRows

/-!
# A complete language and three finite lower-bound tests

Here row checks one candidate, miss checks an entire budget, and clash
asks for one pair of words confusing every candidate for every smaller
budget. Equal lengths are not imposed. Double negations are explicit.
-/

namespace PNP.Pure.Tape.Universal

open Window Window.Choice Slice Roster

variable {Q Γ : Type} {M : Machine Q Γ} {r : Frame} {q : Nat → Nat} {F : Family}
  {g : (n : Nat) → Word n → Bool}

theorem row_losses (lab : Labels F g) :
    (∀ j, ∃ b, row g j b = false) ↔ ∀ d, ∃ b, ¬DFit (budget d) b F := by
  constructor
  · intro losses d
    let s := budget d
    let fails := fun e b => ¬Valid s F e b
    have each : ∀ e ∈ entries s.cap, ∃ b, fails e b := by
      intro e mem
      obtain ⟨k,eq⟩ := observe_mem mem
      obtain ⟨b,bad⟩ := losses (Index.pack d k)
      refine ⟨b,fun ok => Bool.eq_false_iff.mp bad ?_⟩
      exact (row_pack _ _ _ _).trans ((eq _).trans ((test_iff lab).mpr ok))
    obtain ⟨b,none⟩ := common_bound _ fails
      (fun _ _ _ le bad ok => bad (valid_down le ok)) each
    refine ⟨b,fun fit => ?_⟩
    obtain ⟨e,mem,ok⟩ := roster_iff.mp fit
    exact none e mem ok

  · intro losses j
    let d := (Index.unpack j).1
    let k := (Index.unpack j).2
    obtain ⟨b,no⟩ := losses d
    refine ⟨b,Bool.eq_false_iff.mpr fun ok => ?_⟩
    rcases observed (entries (budget d).cap) k with bad | ⟨e,mem,eq⟩
    · exact Bool.noConfusion ((bad _).symm.trans ok)
    · exact no ((covered_iff lab).mp ⟨e,mem,(eq _).symm.trans ok⟩)

theorem cert_labels (h : Shows M r q F) : Labels F (verifyBit M r q) :=
  ⟨h,fun _ _ _ same => verify_same _ _ _ same⟩

theorem hits_rows (lab : Labels F g) (h : Shows M r q F) :
    Hits M r q ↔ ∀ j, ∃ b, row g j b = false :=
  Iff.trans
    ⟨fun hits d => (hits d).elim fun b yes => ⟨b,(h.miss_iff d b).mp yes⟩,
     fun fail d => (fail d).elim fun b no => ⟨b,(h.miss_iff d b).mpr no⟩⟩
    (row_losses lab).symm

theorem clash_criterion (u : Complete F) :
    ¬PeqNP ↔ ∀ d k, ¬ ¬ PairThrough F d k := by
  obtain ⟨_,_,_,_,_,_,_,_,h⟩ := presentation u.1
  exact witness_iff.trans (u.hard.trans h.not_in_p_iff_through)

def Criteria (F : Family) (M : Machine Q Γ) (r : Frame) (q : Nat → Nat) :=
  Window.Within M r ∧ Uniform.Stops M r.time ∧ Shows M r q F ∧
  (PeqNP ↔ ∃ j, ∀ b, row (verifyBit M r q) j b = true) ∧
  (¬PeqNP ↔ ∀ d, ¬ ∀ b, miss M r q d b = false) ∧
  (¬PeqNP ↔ ∀ d, ¬ ∀ b, clash M r q d b = false) ∧
  (Hits M r q ↔ ∀ j, ∃ b, row (verifyBit M r q) j b = false) ∧
  (Hits M r q ↔ ∀ d, ∃ b, clash M r q d b = true)

theorem fixed_tests (u : Complete F) (w : AtWidth F q) :
    ∃ (S Δ : Type) (N : Machine S Δ) (s : Frame), Criteria F N s q := by
  obtain ⟨V,⟨S,Δ,N,time,poly,ok⟩,spec⟩ := w
  let s : Frame := ⟨N.states.length+N.symbols.length,time,poly⟩
  have h : Shows N s q F := shows_of_decides ok spec
  have lab := cert_labels h
  have hard := witness_iff.trans u.hard
  exact ⟨S,Δ,N,s,⟨Nat.le_add_right _ _,Nat.le_add_left _ _⟩,
    fun n x => (ok n x).1,h,equality_row u lab,
    hard.trans h.not_in_p_iff,hard.trans h.not_in_p_iff_clash_rows,
    hits_rows lab h,hits_iff_clash⟩

theorem single_target :
    ∃ (S Δ : Type) (N : Machine S Δ) (s : Frame), Criteria Universal.language N s certSize :=
  fixed_tests universal language_width

theorem linear_target :
    ∃ (G : Family) (S Δ : Type) (N : Machine S Δ) (s : Frame),
      Complete G ∧ Transfer.Target G ∧ Criteria G N s (fun n => n) := by
  obtain ⟨G,u,t,_⟩ := increasing_complete
  obtain ⟨S,Δ,N,s,c⟩ := fixed_tests u t.1
  exact ⟨G,S,Δ,N,s,u,t,c⟩

theorem arithmetic_rows :
    ∃ i, Labels Universal.language (Index.npListing i) ∧
      (PeqNP ↔ ∃ j, ∀ b, row (Index.npListing i) j b = true) ∧
      (¬PeqNP ↔ ∀ j, ¬ ∀ b, row (Index.npListing i) j b = true) ∧
      ((∀ j, ∃ b, row (Index.npListing i) j b = false) ↔
        ∀ d k, PairThrough Universal.language d k) := by
  obtain ⟨i,lab⟩ := np_labels language_np
  obtain ⟨_,_,_,_,_,_,h,_⟩ := single_target
  exact ⟨i,lab,equality_row universal lab,separation_row universal lab,
    (hits_rows lab h).symm.trans h.hits_iff_through⟩

end PNP.Pure.Tape.Universal

#print axioms PNP.Pure.Tape.Universal.row_losses
#print axioms PNP.Pure.Tape.Universal.cert_labels
#print axioms PNP.Pure.Tape.Universal.hits_rows
#print axioms PNP.Pure.Tape.Universal.clash_criterion
#print axioms PNP.Pure.Tape.Universal.fixed_tests
#print axioms PNP.Pure.Tape.Universal.single_target
#print axioms PNP.Pure.Tape.Universal.linear_target
#print axioms PNP.Pure.Tape.Universal.arithmetic_rows
