import PNP.PureWindowBudget

/-!
# A short-window check and a persistent obstruction

For a given length cutoff there is an explicit resource threshold
beyond which no local challenge can succeed. Conversely, for a fixed
NP language outside P, every large enough window defeats any fixed
decider frame. No bound on the start of that tail is asserted.
-/

namespace PNP.Pure.Tape.Window

open PNP.Pure.Tape.Index

variable {e k d b a : Nat} {F : Family}

def tableFrame (b : Nat) : Frame :=
  ⟨2^(b+1)+2,_,Poly.variableN.add (.constant 1)⟩

theorem table_fit (b : Nat) (g : Lookup.Labels) (good : Lookup.Respects g) :
    DFit (tableFrame b) b (fun n x => g n x = true) := by
  obtain ⟨Q,Γ,M,states,symbols,agree⟩ := Lookup.local_iff g |>.mp good b
  exact ⟨Q,Γ,M,⟨Nat.le_of_eq states,
    Nat.le_trans (Nat.le_of_eq symbols)
      (Nat.add_le_add_right (Nat.one_le_pow (b+1) 2 (Nat.zero_lt_succ 1)) 2)⟩,
    fun n hn x => (agree n hn x).1,fun n hn x => bit_congr (agree n hn x).2.symm⟩

theorem table_below (le : 2^(b+1)+2 ≤ d+3) : Below (tableFrame b) (budget d) :=
  ⟨le,fun n => Nat.le_trans
    (Nat.le_trans (Nat.le_succ (n+1)) (Nat.le_of_eq (Nat.one_mul (n+2)).symm))
    (Nat.pow_le_pow_right (Nat.zero_lt_succ _) (Nat.succ_le_succ (Nat.zero_le d)))⟩

theorem NFit.table {r : Frame} {q : Nat → Nat} (fit : NFit r q b F) :
    DFit (tableFrame b) b F := by
  obtain ⟨v,_,_,agree⟩ := fit.entry
  exact (table_fit b (verifyBit v.machine r q)
    (fun _ _ _ h => verify_same _ _ _ h)).transfer agree

theorem short (e k : Nat) (le : 2^(b+1)+2 ≤ d+3) : trial e k d b = false :=
  (passing_iff _ _ _ _).mpr fun _ fit => fit.table.weaken (table_below le)

theorem necessary_size (hit : trial e k d b = true) : d+3 < 2^(b+1)+2 :=
  Nat.lt_of_not_ge fun low => Bool.noConfusion ((short e k low).symm.trans hit)

theorem not_earlier (hit : trial e k d b = true) (le : 2^(a+1) ≤ d) : a < b :=
  Nat.lt_of_not_ge fun low => Nat.not_le_of_lt (necessary_size hit)
    (Nat.le_succ_of_le (Nat.add_le_add_right
      (Nat.le_trans (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) (Nat.succ_le_succ low)) le) 2))

theorem arbitrary_start (hit : ∀ d, ∃ b, trial e k d b = true) (d a : Nat) :
    ∃ b, a < b ∧ trial e k d b = true :=
  (hit (d+2^(a+1))).elim fun b miss => ⟨b,not_earlier miss (Nat.le_add_left _ _),
    trial_grow (Nat.le_refl _) (Nat.le_add_right _ _) miss⟩

def Persistent := ∃ e k, ∀ d, ¬ ¬ ∃ a, ∀ b, a ≤ b → trial e k d b = true

theorem eventually_fails (w : Witness) : Persistent := by
  obtain ⟨F,np,hard⟩ := w
  obtain ⟨r,q,len,all⟩ := global_n np
  obtain ⟨e,le⟩ := covered r
  obtain ⟨k,eq⟩ := clock_complete len
  cases eq
  refine ⟨e,k,?_⟩
  intro d no
  apply (uniform_iff (verifier_labels np)).mp hard (budget d)
  intro bad
  obtain ⟨a,gap⟩ := bad
  apply no
  exact ⟨a,fun b ab => (trial_iff _ _ _ _).mpr
    ⟨F,(all b).weaken len le,fun fit => gap (fit.restrict ab)⟩⟩

theorem persistent_implies (h : Persistent) : BitGap :=
  h.elim fun e he => he.elim fun k hk => ⟨e,k,fun d no =>
    hk d fun t => t.elim fun b hb => no ⟨b,hb b (Nat.le_refl _)⟩⟩

theorem persistent_iff : (¬ ¬ Witness) ↔ ¬ ¬ Persistent :=
  ⟨fun yes no => yes fun w => no (eventually_fails w),
   fun h => finite_iff.mpr fun no => h fun gap => no (bit_iff.mp (persistent_implies gap))⟩

theorem persistent_suffices (h : Persistent) : ¬PeqNP :=
  separation_of_windows (bit_iff.mp (persistent_implies h))

end PNP.Pure.Tape.Window

#print axioms PNP.Pure.Tape.Window.table_fit
#print axioms PNP.Pure.Tape.Window.table_below
#print axioms PNP.Pure.Tape.Window.NFit.table
#print axioms PNP.Pure.Tape.Window.short
#print axioms PNP.Pure.Tape.Window.necessary_size
#print axioms PNP.Pure.Tape.Window.not_earlier
#print axioms PNP.Pure.Tape.Window.arbitrary_start
#print axioms PNP.Pure.Tape.Window.eventually_fails
#print axioms PNP.Pure.Tape.Window.persistent_implies
#print axioms PNP.Pure.Tape.Window.persistent_iff
#print axioms PNP.Pure.Tape.Window.persistent_suffices
