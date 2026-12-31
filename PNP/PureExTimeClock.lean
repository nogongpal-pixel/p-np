import PNP.PureExTimeGrowth
import PNP.PureExPad
import PNP.PureTriplesRun
import PNP.PureTraceQuestion

/-!
# Exponential padding applied to the fixed question

The polynomial cost includes the one-tape preparation, the initial step
of the simulation on triples, and the time for the question itself.
The complement machine halts on every input, including those not used
in the later diagonal argument.
-/

namespace PNP.Pure.Tape.TraceBound.ExTime

open PNP.Pure.Tape.Pad PNP.Pure.Tape.Lift

variable {Q Γ : Type} {d n k : Nat} {T : Nat → Nat} {F : Family}

def cost (T : Nat → Nat) (m : Nat) := 7*(m+1)^2 + (T (3*m) + 1)

def clock (T : Nat → Nat) (d n : Nat) := cost T (loadSize d n)

def asked (d : Nat) : Family :=
  fun n x => Question (width n (2^(n/d))) (encode x (2^(n/d)))

def reject (d : Nat) : Family := fun n x => ¬asked d n x

def Timed (M : Machine Q Γ) (d H C : Nat) : Prop :=
  M.Decides (fun n => 2^(n/2+C)) (reject d) ∧
    ∀ n, H ≤ n → ∀ x : Word n,
      M.halted (M.after x (2^(n/2))).state = true ∧
        (reject d n x ↔ M.result x (2^(n/2)) = true)

theorem cost_poly (poly : Poly T) : Poly (cost T) :=
  ((Poly.constant 7).mul ((Poly.variableN.add (.constant 1)).power 2)).add
    ((poly.compose ((Poly.constant 3).mul Poly.variableN)).add (.constant 1))

theorem half_double (n : Nat) : (n+n)/2 = n :=
  ExPad.div_count (r := 0) (Nat.zero_lt_succ 1) (Nat.two_mul n).symm

theorem bounds (poly : Poly T) :
    ∃ D H C, 0 < D ∧ ∀ d, D ≤ d →
      (∀ n, H ≤ n → clock T d n ≤ 2^(n/2)) ∧
      (∀ n, clock T d n ≤ 2^(n/2+C)) :=
  scaled (cost_poly poly) (Nat.zero_lt_succ 1)

theorem doubled_bound (poly : Poly T) :
    ∃ D H, 0 < D ∧ ∀ d, D ≤ d → ∀ n, H ≤ n →
      7*(n+n+2^((n+n)/d)+1)^2 + (T (3*(n+n+2^((n+n)/d))) + 1) ≤ 2^n := by
  obtain ⟨D,H,_,pos,all⟩ := bounds poly
  refine ⟨D,H,pos,?_⟩
  intro d hd n hn
  have le := (all d hd).1 (n+n) (Nat.le_trans hn (Nat.le_add_right _ _))
  rw [half_double] at le
  exact le

theorem positive_machine (hd : 0 < d) (M : Machine Q Γ) (ok : M.Decides T Question) :
    ∃ (U V : Type) (A : Machine U V), A.Decides (clock T d) (asked d) :=
  ⟨_,_,_,ExPad.quadratic_decides hd (Triples.packed M) (Triples.extra M)
    (Triples.works M ok (fun n => 2^(n/d)))⟩

theorem negative_at (M : Machine Q Γ) (ok : M.Decides T F) (x : Word n) (le : T n ≤ k) :
    (opposite M).halted ((opposite M).after x k).state = true ∧
      ((¬F n x) ↔ (opposite M).result x k = true) :=
  have stop := M.stable x (ok n x).1 le
  have state := (congrArg Config.state (opposite_after M x k)).trans stop
  ⟨(congrArg M.halted state).trans (ok n x).1,(opposite_answer M ok x le).symm⟩

theorem machines (quick : InP Question) :
    ∃ D H C, 0 < D ∧ ∀ d, D ≤ d →
      ∃ (U V : Type) (A : Machine U V), Timed A d H C := by
  obtain ⟨Q,Γ,M,T,poly,ok⟩ := quick
  obtain ⟨D,H,C,pos,all⟩ := bounds poly
  refine ⟨D,H,C,pos,?_⟩
  intro d hd
  obtain ⟨U,V,A,check⟩ := positive_machine (Nat.lt_of_lt_of_le pos hd) M ok
  obtain ⟨late,every⟩ := all d hd
  exact ⟨U,V,opposite A,fun n x => negative_at A check x (every n),
    fun n hn x => negative_at A check x (late n hn)⟩

end PNP.Pure.Tape.TraceBound.ExTime

#print axioms PNP.Pure.Tape.TraceBound.ExTime.cost_poly
#print axioms PNP.Pure.Tape.TraceBound.ExTime.half_double
#print axioms PNP.Pure.Tape.TraceBound.ExTime.bounds
#print axioms PNP.Pure.Tape.TraceBound.ExTime.doubled_bound
#print axioms PNP.Pure.Tape.TraceBound.ExTime.positive_machine
#print axioms PNP.Pure.Tape.TraceBound.ExTime.negative_at
#print axioms PNP.Pure.Tape.TraceBound.ExTime.machines
