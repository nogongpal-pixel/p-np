import PNP.PureMaxObstructionEdit

/-!
# The exponent coefficient can be fixed

A finite prefix can also be realised by a machine with time n+1.
The state table of that machine is allowed to depend on the endpoint.
-/

namespace PNP.Pure.Tape.Peak.Obstruction

open TraceBound Constant

variable {F G : Family} {n b c d : Nat} {Q Γ : Type}
variable {p t : Nat → Nat}

def AtRate (F : Family) (c : Nat) : Prop :=
  ∃ (Q Γ : Type) (M : Machine Q Γ) (d : Nat), M.Decides (fun n => 2^(c*n+d)) F

theorem later (M : Machine Q Γ) (ok : M.Decides t F) (le : ∀ n, t n ≤ p n) :
    M.Decides p F := by
  intro n x
  have stop := M.stable x (ok n x).1 (le n)
  exact ⟨(congrArg M.halted stop).trans (ok n x).1,
    (ok n x).2.trans (bit_congr (congrArg M.accept stop.symm))⟩

theorem AtRate.exp (h : AtRate F c) : InE F := by
  obtain ⟨U,V,A,d,ok⟩ := h
  exact ⟨U,V,A,c,d,ok⟩

theorem rates (h : InE F) : ∃ c, 0 < c ∧ AtRate F c := by
  obtain ⟨U,V,A,c,d,ok⟩ := h
  refine ⟨c+1,Nat.zero_lt_succ _,U,V,A,d,later A ok ?_⟩
  intro n
  exact Nat.pow_le_pow_right (Nat.zero_lt_succ 1)
    (Nat.add_le_add_right (Nat.mul_le_mul_right n (Nat.le_succ c)) d)

theorem read_bound (pos : 0 < c) (n d : Nat) : n+1 ≤ 2^(c*n+d) := by
  have le : n ≤ c*n := Nat.le_trans (Nat.le_of_eq (Nat.one_mul n).symm)
    (Nat.mul_le_mul_right n pos)
  exact Nat.le_trans Nat.lt_two_pow_self (Nat.pow_le_pow_right (Nat.zero_lt_succ 1)
    (Nat.le_trans le (Nat.le_add_right _ _)))

theorem delay_bound {k : Nat} (le : n+1 ≤ k) : delay (n+1) ≤ k*5 := by
  have one := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le n)) le
  have start := Nat.le_trans one (Nat.le_of_eq (Nat.mul_one k).symm)
  unfold delay
  rw [← Nat.add_assoc (1+(n+1)+1)]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add start le) one) le) one

theorem patch_bound (pos : 0 < c) (n d : Nat) :
    delay (n+1)+(delay (n+1)+2^(c*n+d)) ≤ 2^(c*n+(d+4)) := by
  let k := 2^(c*n+d)
  have cost : delay (n+1) ≤ k*5 := delay_bound (read_bound pos n d)
  have step : delay (n+1)+(delay (n+1)+k) ≤ k*5+(k*5+k) :=
    Nat.add_le_add cost (Nat.add_le_add_right cost _)
  have sum : k*5+(k*5+k) = k*11 := (Nat.mul_add k 5 6).symm
  have widen : k*11 ≤ k*16 := Nat.mul_le_mul_left k (by decide)
  have final : k*16 = 2^(c*n+(d+4)) :=
    (powers 2 (c*n+d) 4).trans (congrArg (fun r => 2^r) (Nat.add_assoc (c*n) d 4))
  exact Nat.le_trans step (Nat.le_trans (Nat.le_of_eq sum)
    (Nat.le_trans widen (Nat.le_of_eq final)))

theorem patch_at (M : Machine Q Γ) (pos : 0 < c)
    (ok : M.Decides (fun n => 2^(c*n+d)) F) (b : Nat) :
    ∃ (U V : Type) (N : Machine U V),
      N.Decides (fun n => 2^(c*n+(d+4))) (patched F b) := by
  obtain ⟨U,V,N,run⟩ := patch_machine M ok b
  exact ⟨U,V,N,later N run (fun n => patch_bound pos n d)⟩

theorem AtRate.patch (h : AtRate F c) (pos : 0 < c) (b : Nat) :
    AtRate (patched F b) c := by
  obtain ⟨_,_,M,d,ok⟩ := h
  obtain ⟨U,V,N,run⟩ := patch_at M pos ok b
  exact ⟨U,V,N,d+4,run⟩

theorem patch (h : InE F) (b : Nat) : InE (patched F b) := by
  obtain ⟨_,pos,ok⟩ := rates h
  exact (ok.patch pos b).exp

theorem finite_prefix (b : Nat) :
    ∃ (G : Family) (U V : Type) (A : Machine U V),
      A.states.length = 2^(b+1)+2 ∧ A.symbols.length = 3 ∧
      A.Decides (fun n => n+1) G ∧
      A.Decides (fun n => 2^n) G ∧ (∀ n, n ≤ b → At G maximal n) := by
  obtain ⟨g,resp,good⟩ := finite_labels b
  have ok := Lookup.decides resp b
  exact ⟨_,_,_,Lookup.machine g b,Lookup.state_count _ _,Lookup.symbol_count _ _,
    ok,later _ ok (fun _ => Nat.lt_two_pow_self),good⟩

end PNP.Pure.Tape.Peak.Obstruction

#print axioms PNP.Pure.Tape.Peak.Obstruction.later
#print axioms PNP.Pure.Tape.Peak.Obstruction.AtRate.exp
#print axioms PNP.Pure.Tape.Peak.Obstruction.rates
#print axioms PNP.Pure.Tape.Peak.Obstruction.read_bound
#print axioms PNP.Pure.Tape.Peak.Obstruction.delay_bound
#print axioms PNP.Pure.Tape.Peak.Obstruction.patch_bound
#print axioms PNP.Pure.Tape.Peak.Obstruction.patch_at
#print axioms PNP.Pure.Tape.Peak.Obstruction.AtRate.patch
#print axioms PNP.Pure.Tape.Peak.Obstruction.patch
#print axioms PNP.Pure.Tape.Peak.Obstruction.finite_prefix
