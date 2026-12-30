import PNP.PureWindowLooseIntervals

/-!
# Iterated logarithmic caps

The function lg is the floor of log base two of b+1, characterized
below by inequalities between powers of two. Each cap adds four states
after one or more iterations, including at the empty input.
-/

namespace PNP.Pure.Tape.Window.Loose

def lg : Nat → Nat
  | 0 => 0
  | b+1 => if 2^(lg b+1) ≤ b+2 then lg b+1 else lg b

theorem next_power (m : Nat) : 2^(m+1) = 2^m + 2^m :=
  (Nat.pow_succ 2 m).trans (Nat.mul_two _)

theorem power_large : ∀ m : Nat, m+1 ≤ 2^m
  | 0 => Nat.le_refl _
  | m+1 => Nat.le_trans (Nat.add_le_add (power_large m)
      (Nat.one_le_pow m 2 (Nat.zero_lt_succ 1))) (Nat.le_of_eq (next_power m).symm)

theorem doubled_le : ∀ m : Nat, m+m ≤ 2^m
  | 0 => Nat.zero_le _
  | m+1 => Nat.le_trans (Nat.add_le_add (power_large m) (power_large m))
      (Nat.le_of_eq (next_power m).symm)

theorem linear_below {k m : Nat} (low : k+k ≤ m) : k*m < 2^m := by
  induction k generalizing m with
  | zero => exact Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.zero_mul m)) (Nat.pow_pos (Nat.zero_lt_succ _))
  | succ k ih =>
    cases m with
    | zero => exact False.elim (Nat.not_succ_le_zero _ low)
    | succ m =>
      have le : k+k+1 ≤ m := Nat.le_of_succ_le_succ
        (Nat.le_trans (Nat.le_of_eq (Nat.succ_add k (k+1)).symm) low)
      have enough : k+1 ≤ m := Nat.le_trans (Nat.succ_le_succ (Nat.le_add_left _ _)) le
      have p := ih (Nat.le_of_succ_le le)
      have q := Nat.le_trans (Nat.add_le_add (Nat.le_refl m) enough) (doubled_le m)
      have eq : (k+1)*(m+1) = k*m + (m+(k+1)) :=
        (Nat.mul_succ _ _).trans ((congrArg (fun n => n+(k+1)) (Nat.succ_mul k m)).trans
          (Nat.add_assoc _ _ _))
      exact Nat.lt_of_le_of_lt (Nat.le_of_eq eq)
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le p q)
          (Nat.le_of_eq (next_power m).symm))

theorem lg_bounds : ∀ b, 2^(lg b) ≤ b+1 ∧ b+1 < 2^(lg b+1)
  | 0 => ⟨Nat.le_refl _,Nat.le_refl _⟩
  | b+1 => by
    have prev := lg_bounds b
    by_cases h : 2^(lg b+1) ≤ b+2
    · have next : lg (b+1) = lg b+1 := ite_eq_left h
      rw [next]
      have more := Nat.add_le_add (show b+2 ≤ 2^(lg b+1) from prev.2)
        (Nat.one_le_pow (lg b+1) 2 (Nat.zero_lt_succ 1))
      exact ⟨h,Nat.le_trans more (Nat.le_of_eq (next_power _).symm)⟩
    · have next : lg (b+1) = lg b := ite_eq_right h
      rw [next]
      exact ⟨Nat.le_succ_of_le prev.1,Nat.lt_of_not_le h⟩

theorem le_lg {k b : Nat} : k ≤ lg b ↔ 2^k ≤ b+1 :=
  ⟨fun h => Nat.le_trans (Nat.pow_le_pow_right (Nat.zero_lt_succ _) h) (lg_bounds b).1,
   fun h => Nat.le_of_not_lt fun low => Nat.not_lt_of_ge
     (Nat.le_trans (Nat.pow_le_pow_right (Nat.zero_lt_succ _) low) h) (lg_bounds b).2⟩

theorem lg_mono : Nondecreasing lg :=
  fun i _ le => le_lg.mpr (Nat.le_trans (lg_bounds i).1 (Nat.succ_le_succ le))

theorem lg_sublinear : Sublinear lg :=
  fun k => ⟨2^(k+k),fun b big =>
    have low : k+k ≤ lg b := le_lg.mpr (Nat.le_succ_of_le big)
    Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (linear_below low) (lg_bounds b).1)⟩

def iterateLg : Nat → Nat → Nat
  | 0, b => b
  | k+1, b => lg (iterateLg k b)

theorem iterate_le (b : Nat) : ∀ k, iterateLg k b ≤ b
  | 0 => Nat.le_refl _
  | k+1 =>
    have le := Nat.le_of_succ_le_succ (Nat.le_trans (power_large _) (lg_bounds (iterateLg k b)).1)
    Nat.le_trans le (iterate_le b k)

theorem iterate_mono : ∀ k, Nondecreasing (iterateLg k)
  | 0 => fun _ _ le => le
  | k+1 => fun _ _ le => lg_mono _ _ (iterate_mono k _ _ le)

theorem iterate_large : ∀ k, Unbounded (iterateLg k)
  | 0 => fun n => ⟨n,Nat.le_refl _⟩
  | k+1 => fun n => (iterate_large k (2^n)).elim fun b hb =>
    ⟨b,le_lg.mpr (Nat.le_succ_of_le hb)⟩

theorem iterate_sublinear (k : Nat) : Sublinear (iterateLg (k+1)) :=
  fun r => (lg_sublinear r).elim fun a small => ⟨a,fun b le =>
    Nat.le_trans (Nat.mul_le_mul_left r (lg_mono _ _ (iterate_le b k))) (small b le)⟩

theorem Sublinear.plus {c : Nat → Nat} (h : Sublinear c) (d : Nat) :
    Sublinear (fun b => c b+d) := by
  intro k
  obtain ⟨m,after⟩ := h (k+k)
  refine ⟨m+(k+k)*d,?_⟩
  intro b le
  have high := after b (Nat.le_trans (Nat.le_add_right _ _) le)
  have extra := Nat.le_trans (Nat.le_add_left _ _) le
  have bound : (k+k)*(c b+d) ≤ b+b :=
    Nat.le_trans (Nat.le_of_eq (Nat.mul_add _ _ _)) (Nat.add_le_add high extra)
  have eq : 2*(k*(c b+d)) = (k+k)*(c b+d) :=
    (Nat.two_mul _).trans (twice_product k _)
  exact Nat.le_of_mul_le_mul_left
    (Nat.le_trans (Nat.le_of_eq eq) (Nat.le_trans bound (Nat.le_of_eq (Nat.two_mul b).symm)))
    (Nat.zero_lt_succ _)

def logCap (k b : Nat) := iterateLg (k+1) b + 4

theorem logCap_properties (k : Nat) :
    Nondecreasing (logCap k) ∧ Unbounded (logCap k) ∧ Sublinear (logCap k) :=
  ⟨fun i j le => Nat.add_le_add_right (iterate_mono (k+1) i j le) 4,
   fun m => (iterate_large (k+1) m).elim fun b hb => ⟨b,Nat.le_trans hb (Nat.le_add_right _ _)⟩,
   (iterate_sublinear k).plus 4⟩

theorem logarithmic_intervals (k : Nat) (f : Nat → Nat) :
    ∃ T : Nat → Bool, let F := Uniform.Prefix.language T
      ¬InNP F ∧ ¬InNP (Order.complement F) ∧
      Intervals F (logCap k) f ∧ FailureIntervals F (logCap k) :=
  have h := logCap_properties k
  alternating_intervals _ f h.1 h.2.1 h.2.2

theorem logarithmic_tail {F : Family} (k a : Nat)
    (fit : ∀ b, a ≤ b → NFit (linear (logCap k b)) (fun _ => 0) b F) : InP F :=
  sublinear_tail (logCap_properties k).2.2 a fit

end PNP.Pure.Tape.Window.Loose

#print axioms PNP.Pure.Tape.Window.Loose.next_power
#print axioms PNP.Pure.Tape.Window.Loose.power_large
#print axioms PNP.Pure.Tape.Window.Loose.doubled_le
#print axioms PNP.Pure.Tape.Window.Loose.linear_below
#print axioms PNP.Pure.Tape.Window.Loose.lg_bounds
#print axioms PNP.Pure.Tape.Window.Loose.le_lg
#print axioms PNP.Pure.Tape.Window.Loose.lg_mono
#print axioms PNP.Pure.Tape.Window.Loose.lg_sublinear
#print axioms PNP.Pure.Tape.Window.Loose.iterate_le
#print axioms PNP.Pure.Tape.Window.Loose.iterate_mono
#print axioms PNP.Pure.Tape.Window.Loose.iterate_large
#print axioms PNP.Pure.Tape.Window.Loose.iterate_sublinear
#print axioms PNP.Pure.Tape.Window.Loose.Sublinear.plus
#print axioms PNP.Pure.Tape.Window.Loose.logCap_properties
#print axioms PNP.Pure.Tape.Window.Loose.logarithmic_intervals
#print axioms PNP.Pure.Tape.Window.Loose.logarithmic_tail
