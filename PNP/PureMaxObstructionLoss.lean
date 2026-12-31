import PNP.PureMaxObstructionRate

/-!
# A witnessed loss, a tail of maxima and a negative statement

No conversion of a negated universal claim into an existential witness
over the natural numbers is made here. At a single length and for
a specified exponential-time language, the two alternatives do split.
-/

namespace PNP.Pure.Tape.Peak.Obstruction

open TraceBound Universal

variable {F G : Family} {n b c d : Nat} {f : Bits}

theorem has_table (h : InE F) (n : Nat) :
    ∃ g : Bits, ∀ x : Word n, F n x ↔ g (value x) = true := by
  obtain ⟨_,_,M,c,d,ok⟩ := h
  obtain ⟨p,_,eq⟩ := M.compile n (2^(c*n+d))
  refine ⟨fun j => output p (fun i => dig j i.val),?_⟩
  intro x
  have same : Same x (fun i => dig (value x) i.val) :=
    fun i => ((dig_value x i.val).trans (Lift.in_word x i.isLt)).symm
  exact (ok n x).2.trans (bit_congr ((eq x).symm.trans (program_respects p same)))

theorem alternatives_at (h : InE F) (n : Nat) : Hardest F n ∨ Loss F n := by
  obtain ⟨g,ok⟩ := has_table h n
  obtain ⟨s,_,f,top⟩ := optimum n
  cases s with
  | zero => exact .inl fun _ _ u => (top.2 u).1.mono (Nat.zero_le _)
  | succ s =>
    rcases fits_cases n g s with yes | no
    · obtain ⟨p,le,solve⟩ := yes
      exact .inr ⟨p,fun x => (ok x).trans (bit_congr (solve x).symm),f,
        fun small => top.1 ⟨p.size,Nat.lt_succ_of_le le,small⟩⟩
    · refine .inl ?_
      intro p solves u
      have lt : s < p.size := Nat.lt_of_not_ge fun le =>
        no ⟨p,le,fun x => bits_eq ((solves x).symm.trans (ok x))⟩
      exact (top.2 u).1.mono lt

theorem hardest_iff (h : InE F) (n : Nat) : Hardest F n ↔ ¬Loss F n :=
  ⟨Hardest.excludes,fun no => (alternatives_at h n).elim id (fun yes => (no yes).elim)⟩

theorem loss_iff (h : InE F) (n : Nat) : Loss F n ↔ ¬Hardest F n :=
  ⟨fun bad hard => hard.excludes bad,
    fun no => (alternatives_at h n).elim (fun yes => (no yes).elim) id⟩

def OneLoss : Prop := ∀ F, InE F → ∃ n, Loss F n

def LateLoss : Prop := ∀ F, InE F → ∀ b, ∃ n, b < n ∧ Loss F n

def Tail : Prop := ∃ F, InE F ∧ ∃ b, ∀ n, b < n → Hardest F n

theorem late_at_rate (pos : 0 < c) :
    (∀ F, AtRate F c → ∃ n, Loss F n) ↔
    (∀ F, AtRate F c → ∀ b, ∃ n, b < n ∧ Loss F n) := by
  constructor
  · intro loses F time b
    obtain ⟨n,small⟩ := loses _ (time.patch pos b)
    rcases Nat.lt_or_ge b n with lt | le
    · exact ⟨n,lt,(late F lt).symm.loss small⟩
    · exact ((hardest n).excludes ((early F le).symm.loss small)).elim
  · intro h F time
    obtain ⟨n,_,loss⟩ := h F time 0
    exact ⟨n,loss⟩

theorem one_iff_late : OneLoss ↔ LateLoss := by
  constructor
  · intro loses F e
    obtain ⟨_,pos,t⟩ := rates e
    exact (late_at_rate pos).mp (fun _ h => loses _ h.exp) _ t
  · intro h F e
    obtain ⟨n,_,small⟩ := h F e 0
    exact ⟨n,small⟩

theorem everywhere_iff_tail : Everywhere ↔ Tail := by
  constructor
  · rintro ⟨F,e,all⟩
    exact ⟨F,e,0,fun n _ => all n⟩
  · rintro ⟨F,e,b,all⟩
    refine ⟨_,patch e b,?_⟩
    intro n
    rcases Nat.lt_or_ge b n with lt | le
    · exact (late F lt).hardest (all n lt)
    · exact (early F le).hardest (hardest n)

theorem negative_iff :
    (¬Everywhere) ↔ ∀ F, InE F → ∀ b, ¬¬∃ n, b < n ∧ Loss F n := by
  constructor
  · intro no F e b none
    refine no (everywhere_iff_tail.mpr ⟨F,e,b,?_⟩)
    exact fun n lt => (hardest_iff e n).mpr (fun h => none ⟨n,lt,h⟩)
  · intro h
    rintro ⟨F,e,all⟩
    exact h F e 0 (fun ex => ex.elim fun n r => (all n).excludes r.2)

theorem canonical_iff :
    InE maximal ↔ ∃ F, InE F ∧ ∃ b, ∀ n, b < n → At F maximal n := by
  constructor
  · intro e
    exact ⟨_,e,0,fun _ _ _ => Iff.rfl⟩
  · rintro ⟨F,e,b,same⟩
    apply (patch e b).change
    intro n x
    rcases Nat.lt_or_ge b n with lt | le
    · exact (same n lt x).symm.trans ((late F lt x).symm)
    · exact (early F le x).symm

theorem finite_failure_impossible (b : Nat) :
    ∃ F, InP F ∧ (∀ c, 0 < c → AtRate F c) ∧
      ∀ n, n ≤ b → Hardest F n ∧ ¬Loss F n := by
  obtain ⟨F,U,V,A,_,_,ok,_,earlyMatch⟩ := finite_prefix b
  have easy : InP F := ⟨U,V,A,_,Poly.variableN.add (.constant 1),ok⟩
  refine ⟨F,easy,fun c pos => ⟨U,V,A,0,later _ ok (fun n => read_bound pos n 0)⟩,?_⟩
  intro n le
  have hard := (earlyMatch n le).hardest (hardest n)
  exact ⟨hard,hard.excludes⟩

theorem negative_suffices (no : ¬Everywhere) : ¬PeqNP :=
  fun eq => no (peak_of_equality eq)

theorem canonical_suffices (no : ¬InE maximal) : ¬PeqNP :=
  fun eq => no (maximal_in_e eq)

end PNP.Pure.Tape.Peak.Obstruction

#print axioms PNP.Pure.Tape.Peak.Obstruction.has_table
#print axioms PNP.Pure.Tape.Peak.Obstruction.alternatives_at
#print axioms PNP.Pure.Tape.Peak.Obstruction.hardest_iff
#print axioms PNP.Pure.Tape.Peak.Obstruction.loss_iff
#print axioms PNP.Pure.Tape.Peak.Obstruction.late_at_rate
#print axioms PNP.Pure.Tape.Peak.Obstruction.one_iff_late
#print axioms PNP.Pure.Tape.Peak.Obstruction.everywhere_iff_tail
#print axioms PNP.Pure.Tape.Peak.Obstruction.negative_iff
#print axioms PNP.Pure.Tape.Peak.Obstruction.canonical_iff
#print axioms PNP.Pure.Tape.Peak.Obstruction.finite_failure_impossible
#print axioms PNP.Pure.Tape.Peak.Obstruction.negative_suffices
#print axioms PNP.Pure.Tape.Peak.Obstruction.canonical_suffices
