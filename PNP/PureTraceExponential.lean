import PNP.PureTraceScale

/-!
# A fixed family of address queries with exponential circuit size

The conclusion is an integer inequality at every sufficiently long
length. The word of length m names an individual bit of the exact
computation of one fixed polynomial-time machine. The definition of
Exponential uses no real arithmetic.
-/

namespace PNP.Pure.Tape.TraceBound

variable {Q Γ : Type}

def addresses (M : Machine Q Γ) (R d : Nat) : Family :=
  fun m y =>
    let l := level d m
    readRecord M (standard (code M R) (2^l)) (l*d) y = true

def Exponential (F : Family) :=
  ∃ K H : Nat, 0 < K ∧ ∀ m, H ≤ m → ∀ p : Program (Fin m),
    Solves p (F m) → 2^m < p.size^K

def HardRecords : Prop :=
  ∃ (Q Γ : Type) (M : Machine Q Γ) (R d : Nat),
    Timely M ∧ Legal M R ∧ 0 < d ∧ Exponential (addresses M R d)

theorem large_records (h : CompactCone) : HardRecords := by
  obtain ⟨Q,Γ,M,R,d,H,timely,legal,pd,hard⟩ := h
  have many : 0 < scale d := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 5) (Nat.le_add_left _ _)
  refine ⟨Q,Γ,M,R,d,timely,legal,pd,scale d + scale d,(H+3)*scale d,
    Nat.lt_of_lt_of_le many (Nat.le_add_right _ _),?_⟩
  intro m long p solves
  have full := level_large long
  have big := Nat.le_trans (Nat.le_add_left _ _) full
  have pos := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) big
  obtain ⟨room,each⟩ := hard _ (Nat.le_trans (Nat.le_add_right _ _) full)
  have standardLow := (each _ (standard_starts _ room)).2
  exact scaled_power pos (flatten_lower (level_room pos) (tags_room pd big) standardLow p solves)

theorem hard_if_linear (h : PolyCone linear) : HardRecords :=
  large_records (compact_cone h)

theorem hard_if_quick (h : InP Question) : HardRecords :=
  hard_if_linear (timed_linear h)

theorem hard_if_collapse (cert : SecondLevel Question) (eq : PeqNP) : HardRecords :=
  hard_if_quick (collapse eq cert)

theorem Exponential.not_small {F : Family} (h : Exponential F) : ¬Small F := by
  obtain ⟨K,H,_,hard⟩ := h
  rintro ⟨s,len,all⟩
  obtain ⟨J,eventually⟩ := Balance.eventual (len.power K)
  obtain ⟨p,size,solves⟩ := all (H+J)
  exact Nat.not_le_of_lt (hard _ (Nat.le_add_right _ _) p solves)
    (Nat.le_trans (Nat.pow_le_pow_left size K) (eventually _ (Nat.le_add_left _ _)))

theorem excludes_quick (small : ¬HardRecords) : ¬InP Question :=
  fun quick => small (hard_if_quick quick)

theorem excludes_collapse (cert : SecondLevel Question) (small : ¬HardRecords) : ¬PeqNP :=
  fun eq => small (hard_if_collapse cert eq)

end PNP.Pure.Tape.TraceBound

#print axioms PNP.Pure.Tape.TraceBound.large_records
#print axioms PNP.Pure.Tape.TraceBound.hard_if_linear
#print axioms PNP.Pure.Tape.TraceBound.hard_if_quick
#print axioms PNP.Pure.Tape.TraceBound.hard_if_collapse
#print axioms PNP.Pure.Tape.TraceBound.Exponential.not_small
#print axioms PNP.Pure.Tape.TraceBound.excludes_quick
#print axioms PNP.Pure.Tape.TraceBound.excludes_collapse
