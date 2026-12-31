import PNP.PurePeakBracket

/-!
# One verifier realizing the whole ladder of fixed size lower bounds

The verifier sees one combined word. For a prescribed bound P only
the witness polynomial is changed. The short arity used to prove a
lower bound is never supplied as machine advice.
-/

namespace PNP.Pure.Tape.Peak.Slices

open TraceBound Universal Lift

variable {N n m s t i j k a b p L R I : Nat}
variable {Q Γ : Type} {M : Machine Q Γ} {T P q : Nat → Nat} {F V : Family}

def ladder (M : Machine Q Γ) (T P : Nat → Nat) (N : Nat) :=
  let b := padded P N
  let l := LengthCode.bound M T b
  b + LengthCode.reserved l + l

theorem ladder_poly (M : Machine Q Γ) (clock : Poly T) (price : Poly P) :
    Poly (ladder M T P) := by
  have b := padded_poly price
  have l := (LengthCode.bound_poly M clock).compose b
  exact (b.add (LengthCode.reserved_poly.compose l)).add l

def Steps (V : Family) (q : Nat → Nat) : Family :=
  fun N u => ∃ y : Word (q N), V (N+q N) (append u y)

def Outruns (F : Family) (P : Nat → Nat) :=
  ∃ H, ∀ N, H ≤ N → ∀ c : Program (Fin N), Solves c (F N) → P N < c.size

theorem steps_np (fast : InP V) (poly : Poly q) : InNP (Steps V q) :=
  ⟨V,q,fast,poly,fun _ _ => Iff.rfl⟩

theorem all_slices (dec : M.Decides T request) (clock : Poly T)
    (fits : Suits P N n) : Contains (Steps (valid M T) (ladder M T P)) N n := by
  obtain ⟨room,_,lo,hi⟩ := fits
  obtain ⟨m,len⟩ := difference lo
  have size := Nat.le_trans (Nat.le_of_eq len.symm) hi
  have extra := Nat.le_trans (Nat.le_add_left _ _) size
  have time := lengths_increase (LengthCode.bound_poly M clock) size
  have space := Nat.add_le_add extra (lengths_increase LengthCode.reserved_poly time)
  intro x
  exact exact_width dec (strip_reads room x) room len
    (Nat.le_trans space (Nat.le_add_right _ _))
    (Nat.le_trans time (Nat.le_add_left _ _))

theorem against (dec : M.Decides T request) (clock : Poly T) (poly : Poly P) :
    Outruns (Steps (valid M T) (ladder M T P)) P := by
  obtain ⟨H,all⟩ := suits poly
  refine ⟨H,fun N late c ok => ?_⟩
  obtain ⟨n,fits⟩ := all N late
  exact over fits (all_slices dec clock fits) ok

theorem under_request (fast : InP request) :
    ∃ V, InP V ∧ ∀ P, Poly P → ∃ q, Poly q ∧ Outruns (Steps V q) P := by
  obtain ⟨_,_,M,T,clock,dec⟩ := fast
  exact ⟨_,valid_p M T clock,fun P poly =>
    ⟨_,ladder_poly M clock poly,against dec clock poly⟩⟩

def FixedPowers : Prop :=
  ∃ V, InP V ∧ ∀ P, Poly P →
    ∃ q, Poly q ∧ InP (Steps V q) ∧ Small (Steps V q) ∧ Outruns (Steps V q) P

theorem of_equality (eq : PeqNP) : FixedPowers := by
  obtain ⟨V,fast,h⟩ := under_request (request_p eq)
  refine ⟨V,fast,?_⟩
  intro P poly
  obtain ⟨q,len,high⟩ := h P poly
  have f := (eq _).mpr (steps_np fast len)
  exact ⟨q,len,f,p_subset_small f,high⟩

theorem at_fixed_cost (eq : PeqNP) (poly : Poly P) :
    ∃ F, InP F ∧ InNP F ∧ Small F ∧ Outruns F P := by
  obtain ⟨V,fast,h⟩ := of_equality eq
  obtain ⟨q,len,f,small,high⟩ := h P poly
  exact ⟨_,f,steps_np fast len,small,high⟩

theorem no_single {F : Family} (small : Small F) :
    ¬∀ P, Poly P → Outruns F P := by
  obtain ⟨P,poly,all⟩ := small
  intro beats
  obtain ⟨H,high⟩ := beats P poly
  obtain ⟨p,le,ok⟩ := all H
  exact Nat.not_lt_of_le le (high H (Nat.le_refl H) p ok)

end PNP.Pure.Tape.Peak.Slices

#print axioms PNP.Pure.Tape.Peak.Slices.ladder_poly
#print axioms PNP.Pure.Tape.Peak.Slices.steps_np
#print axioms PNP.Pure.Tape.Peak.Slices.all_slices
#print axioms PNP.Pure.Tape.Peak.Slices.against
#print axioms PNP.Pure.Tape.Peak.Slices.under_request
#print axioms PNP.Pure.Tape.Peak.Slices.of_equality
#print axioms PNP.Pure.Tape.Peak.Slices.at_fixed_cost
#print axioms PNP.Pure.Tape.Peak.Slices.no_single
