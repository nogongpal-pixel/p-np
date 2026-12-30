import PNP.PureWindowLooseSparse
import PNP.PureWindowLooseBound
import PNP.PureWindowBit

/-!
# Long intervals of success and failure for the same language

Finite decidability of DFit for a Boolean target and the explicit
code cutoff for Misses give actual late failures, without a choice
principle or double negation. A cap enlarged over a fixed future
interval also remains sublinear.
-/

namespace PNP.Pure.Tape.Window.Loose

open PNP.Pure.Tape.Uniform.Prefix

variable {R : Type} {F : Family} {a b k : Nat} {c : Nat → Nat} {T : Nat → Bool}

theorem Reader.scanner_fit {A : Reader R} (size : A.states.length ≤ capacity k)
    (h : A.Fits F b) : DFit (linear (capacity k+2)) b F := by
  have count : A.scanner.states.length = A.states.length+2 :=
    congrArg (fun j => j+2) (mapped_length _ _)
  have symbols : 3 ≤ capacity k+2 :=
    Nat.le_trans (Nat.le_add_left 3 (k+k)) (Nat.le_add_right _ _)
  exact ⟨_,_,A.scanner,⟨Nat.le_trans (Nat.le_of_eq count) (Nat.add_le_add_right size 2),symbols⟩,
    fun n _ x => congrArg A.scanner.halted (A.final_state x),
    fun n le x => (h n le x).trans (bit_congr (congrArg A.scanner.accept (A.final_state x)).symm)⟩

def Local (c : Nat → Nat) (F : Family) (b : Nat) :=
  NFit (linear (c b)) (fun _ => 0) b F

theorem local_cases (c : Nat → Nat) (T : Nat → Bool) (b : Nat) :
    Local c (language T) b ∨ ¬Local c (language T) b := by
  have eq := matches_iff (linear (c b)) b (fun n _ => T n) (fun _ _ _ _ => rfl)
  exact match Bool.decEq (matchBit (linear (c b)) b (fun n _ => T n)) true with
    | .isTrue ok => .inl (zero_iff.mpr (eq.mp ok))
    | .isFalse no => .inr fun yes => no (eq.mpr (zero_iff.mp yes))

theorem finite_chain (A : Reader R) (size : A.states.length ≤ capacity (c a))
    (first : A.Fits F a) (le : a ≤ b)
    (overlap : ∀ i, a ≤ i → capacity (c i) + capacity (c (i+1)) ≤ i+2)
    (dec : ∀ i, Local c F i ∨ ¬Local c F i) :
    (∃ j, a ≤ j ∧ ¬Local c F j) ∨ MatchesReader A F b (c b) := by
  induction le with
  | refl => exact .inr ⟨_,A,size,first,fun _ _ => rfl⟩
  | @step i ai ih =>
    cases ih with
    | inl gap => exact .inl gap
    | inr earlier =>
      cases dec (i+1) with
      | inr no => exact .inl ⟨_,Nat.le_succ_of_le ai,no⟩
      | inl yes =>
        obtain ⟨S,B,cap,read,agree⟩ := earlier
        obtain ⟨U,C,cap',read'⟩ := finite_reader yes
        have sum := Nat.le_trans (Nat.add_le_add cap cap') (overlap i ai)
        have eq := B.extend C read (read'.restrict (Nat.le_succ _)) sum
        exact .inr ⟨U,C,cap',read',fun n x => (agree n x).trans (eq n x)⟩

theorem Misses.late_failure (miss : Misses (language T)) (small : Sublinear c) (t : Nat) :
    ∃ b, t ≤ b ∧ ¬Local c (language T) b := by
  obtain ⟨m,overlap⟩ := small.overlaps
  let a := t+m
  have first : t ≤ a := Nat.le_add_right _ _
  cases local_cases c T a with
  | inr no => exact ⟨a,first,no⟩
  | inl yes =>
    obtain ⟨R,A,size,read⟩ := finite_reader yes
    obtain ⟨b,le,no⟩ := miss.excludes_d (linear (capacity (c a)+2)) a
    have wide : ∀ i, a ≤ i → capacity (c i) + capacity (c (i+1)) ≤ i+2 :=
      fun i ai => overlap i (Nat.le_trans (Nat.le_add_left _ _) ai)
    cases finite_chain A size read le wide (local_cases c T) with
    | inl gap => exact gap.elim fun j hj => ⟨j,Nat.le_trans first hj.1,hj.2⟩
    | inr last =>
      obtain ⟨S,B,_,ok,agree⟩ := last
      have covers : A.Fits (language T) b :=
        fun n low x => (ok n low x).trans (bit_congr (agree _ _).symm)
      exact False.elim (no b (Nat.le_refl _) (Reader.scanner_fit size covers))

theorem Local.reverse (h : Local c (Order.complement (language T)) b) :
    Local c (language T) b := by
  obtain ⟨Q,Γ,M,size,stop,ok⟩ := zero_iff.mp h
  let flip := fun q => !(M.accept q)
  let N : Machine Q Γ := {M with accept := flip}
  have eq : ∀ {n} (x : Word n) (t : Nat), (N.after x t).state = (M.after x t).state :=
    fun x t => congrArg Config.state (Uniform.relabel M flip x t)
  refine zero_iff.mpr ⟨Q,Γ,N,size,fun n le x =>
    (congrArg M.halted (eq x _)).trans (stop n le x),?_⟩
  intro n le x
  have opposite : T n = true ↔ ¬M.result x (n+1) = true :=
    ⟨fun yes bad => (ok n le x).mpr bad yes,
     fun no => stable_true fun bad => no ((ok n le x).mp bad)⟩
  exact opposite.trans ((invert_iff _).symm.trans (bit_congr (congrArg flip (eq x _)).symm))

theorem Local.earlier {d : Nat → Nat} (h : Local c F b)
    (le : a ≤ b) (size : c b ≤ d a) : Local d F a :=
  zero_iff.mpr (((zero_iff.mp h).restrict le).weaken ⟨size,fun _ => Nat.le_refl _⟩)

theorem scale_products (r k : Nat) : ∀ n, r*(k*n) = (r*k)*n
  | 0 => rfl
  | n+1 => (Nat.mul_add r (k*n) k).trans (congrArg (fun j => j+r*k) (scale_products r k n))

theorem Sublinear.scale (small : Sublinear c) (k : Nat) :
    Sublinear (fun b => c ((k+1)*b)) := by
  intro j
  obtain ⟨a,bound⟩ := small ((k+1)*j)
  refine ⟨a,?_⟩
  intro b le
  have late := Nat.le_trans le (Nat.le_mul_of_pos_left b (Nat.zero_lt_succ k))
  exact Nat.le_of_mul_le_mul_left
    (Nat.le_trans (Nat.le_of_eq (scale_products (k+1) j _)) (bound _ late))
    (Nat.zero_lt_succ k)

def FailureIntervals (F : Family) (c : Nat → Nat) :=
  ∀ k t, ∃ a, t ≤ a ∧ ∀ b, a ≤ b → b ≤ (k+1)*a →
    ¬Local c F b ∧ ¬Local c (Order.complement F) b

theorem Misses.failures (miss : Misses (language T)) (mono : Nondecreasing c)
    (small : Sublinear c) : FailureIntervals (language T) c := by
  intro k t
  obtain ⟨a,late,no⟩ := miss.late_failure (small.scale k) t
  refine ⟨a,late,?_⟩
  intro b lo hi
  have impossible : ¬ Local c (language T) b :=
    fun fit => no (fit.earlier lo (mono _ _ hi))
  exact ⟨impossible,fun fit => impossible fit.reverse⟩

theorem alternating_intervals (c f : Nat → Nat) (mono : Nondecreasing c)
    (large : Unbounded c) (small : Sublinear c) :
    ∃ T : Nat → Bool, let F := language T
      ¬InNP F ∧ ¬InNP (Order.complement F) ∧ Intervals F c f ∧ FailureIntervals F c := by
  obtain ⟨u,high⟩ := thresholds large
  have both := (sparse_signs u f).misses
  exact ⟨sparse u f,both.1.outside,both.2.outside,sparse_intervals u f mono high,
    both.1.failures mono small⟩

end PNP.Pure.Tape.Window.Loose

#print axioms PNP.Pure.Tape.Window.Loose.Reader.scanner_fit
#print axioms PNP.Pure.Tape.Window.Loose.local_cases
#print axioms PNP.Pure.Tape.Window.Loose.finite_chain
#print axioms PNP.Pure.Tape.Window.Loose.Misses.late_failure
#print axioms PNP.Pure.Tape.Window.Loose.Local.reverse
#print axioms PNP.Pure.Tape.Window.Loose.Local.earlier
#print axioms PNP.Pure.Tape.Window.Loose.scale_products
#print axioms PNP.Pure.Tape.Window.Loose.Sublinear.scale
#print axioms PNP.Pure.Tape.Window.Loose.Misses.failures
#print axioms PNP.Pure.Tape.Window.Loose.alternating_intervals
