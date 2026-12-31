import PNP.PureCrossQuadratic

/-!
# Fixed NP languages defeating every subquadratic one-tape frame

Bad decider windows occur on an entire tail, without double negation.
The state and symbol limits of each opponent are fixed. This proves
nothing about the failure of general polynomial clocks.
-/

namespace PNP.Pure.Tape.Bounds

open Triangle Window

variable {F G : Family} {r : Frame} {q : Nat → Nat} {k s b : Nat}

def Subquadratic (T : Nat → Nat) :=
  ∀ c : Nat, ∃ m, ∀ n, m ≤ n → c*T n < n*n

def Resistant (F : Family) :=
  ∀ r : Frame, Subquadratic r.time → ∃ m, ∀ b, m ≤ b → ¬ DFit r b F

theorem length_lower (k : Nat) : k+1 ≤ N k :=
  Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ 107)) (Nat.le_of_eq (N_eq k).symm)

theorem slice_bound (matrix : HasMatrix F) (s : Nat) (pos : 0 < s) :
    ∃ m, ∀ k, m ≤ k → ∀ r : Frame, r.cap ≤ 2^s → ∀ b, N k ≤ b →
      DFit r b F → N k * N k ≤ 432*s*r.time (N k) := by
  obtain ⟨i,all⟩ := quadratic_all
  refine ⟨i+4*s,?_⟩
  intro k low r cap b le fit
  obtain ⟨Q,Γ,M,size,stop,ok⟩ := fit
  exact all k (Nat.le_trans (Nat.le_add_right _ _) low) s pos
    (Nat.le_trans (Nat.le_add_left _ _) low) F matrix Q Γ M _
    (fun x => ⟨stop _ le x,ok _ le x⟩) (Nat.le_trans size.1 cap)

theorem resistant (matrix : HasMatrix F) : Resistant F := by
  intro r slow
  let s := r.cap+1
  obtain ⟨m,lower⟩ := slice_bound matrix s (Nat.zero_lt_succ _)
  obtain ⟨i,upper⟩ := slow (432*s)
  let k := m+i
  have low : i ≤ N k := Nat.le_trans (Nat.le_succ_of_le (Nat.le_add_left i m)) (length_lower k)
  have cap : r.cap ≤ 2^s := Nat.le_trans (Nat.le_succ r.cap) (Nat.le_of_lt (grow s))
  exact ⟨N k,fun b le fit => Nat.not_le_of_lt (upper _ low)
    (lower k (Nat.le_add_right _ _) r cap b le fit)⟩

def PartialGap (r : Frame) (q : Nat → Nat) :=
  ∀ d : Frame, Subquadratic d.time → ∃ m, ∀ b, m ≤ b → failsAt r q d b = true

theorem realized (matrix : HasMatrix F) (all : ∀ b, NFit r q b F) :
    PartialGap r q :=
  fun d slow => (resistant matrix d slow).elim fun m tail =>
    ⟨m,fun b le => (fails_iff _ _ _ _).mpr ⟨F,all b,tail b le⟩⟩

theorem targeted (np : InNP G) :
    ∃ F p, InNP F ∧ (∀ n, Increasing (F n)) ∧ HasMatrix F ∧
      Poly p ∧ Embeds G F p ∧ (Small F → Small G) ∧ Resistant F := by
  obtain ⟨F,p,check,inc,mat,len,_,code,cost⟩ := fixed_target np
  exact ⟨F,p,check,inc,mat,len,code,cost,resistant mat⟩

theorem exact_width {Q Γ : Type} (M : Machine Q Γ) {V : Family} {T : Nat → Nat}
    (poly : Poly T) (decides : M.Decides T V) : AtWidth (H M T) (fun n => n) :=
  ⟨_,Lift.verifier_time (M₂ M) (Lift.clock_poly (Lift.clock_poly poly))
    (lifted_twice M poly decides),fun _ _ => Iff.rfl⟩

theorem partial_gap :
    ∃ F e, InNP F ∧ (∀ n, Increasing (F n)) ∧ HasMatrix F ∧
      (∀ b, NFit (budget e) (fun n => n) b F) ∧ Resistant F ∧
      PartialGap (budget e) (fun n => n) := by
  obtain ⟨Q,Γ,M,T,poly,decides⟩ := Alternating.linear
  obtain ⟨r,all⟩ := global_width (exact_width M poly decides)
  obtain ⟨e,le⟩ := Window.covered r
  have fit := fun b => (all b).weaken Poly.variableN le
  have mat := matrix M poly decides
  exact ⟨H M T,e,H_np M poly decides,H_increasing M poly decides,
    mat,fit,resistant mat,realized mat fit⟩

end PNP.Pure.Tape.Bounds

#print axioms PNP.Pure.Tape.Bounds.length_lower
#print axioms PNP.Pure.Tape.Bounds.slice_bound
#print axioms PNP.Pure.Tape.Bounds.resistant
#print axioms PNP.Pure.Tape.Bounds.realized
#print axioms PNP.Pure.Tape.Bounds.targeted
#print axioms PNP.Pure.Tape.Bounds.exact_width
#print axioms PNP.Pure.Tape.Bounds.partial_gap
