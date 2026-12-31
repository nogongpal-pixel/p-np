import PNP.PureMaxObstructionStretch
import PNP.PureETime

/-!
# Closure at a linear change of length

The preparatory wrappers are the ones used for polynomial padding.
Here the simulated machine itself can have an exponential clock.
-/

namespace PNP.Pure.Tape.Peak.Obstruction

open TraceBound Pad Pad.Prefix

variable {Q Γ : Type} {p t : Nat → Nat} {F : Family}

def CanSeed (p : Nat → Nat) : Prop :=
  Poly p ∧ ∀ {Q Γ : Type} (A : Machine Q Γ) (mark : Option Bool → Γ)
    {t : Nat → Nat} {F : Family}, ExpBound t → Seeded A mark p t F → InE F

theorem empty_seed : CanSeed (fun _ => 0) := by
  refine ⟨Poly.constant 0,?_⟩
  intro Q Γ A mark t F cost ok
  apply InE.of_decides A cost
  intro n x
  have start : Shadow id id (A.load x) (seed A mark x 0) := by
    refine ⟨rfl,rfl,?_⟩
    intro j
    have q : row A mark x 0 j = plain A (letter x j) :=
      ite_eq_right (Nat.not_lt_zero _)
    exact (letter_plain A x j).symm.trans q.symm
  have out := same_result start (ok n x)
  exact (congrArg (fun v => Outcome A v (F n x)) (march_load A x (t n))).mp out

theorem CanSeed.grow (seeded : CanSeed p) (single : Bool) :
    CanSeed (fun n => target single n (p n)) := by
  refine ⟨target_poly seeded.1 single,?_⟩
  intro Q Γ A mark t F cost ok
  have price := (ExpBound.of_poly (expense_poly seeded.1 single)).add cost
  apply seeded.2 (machine A mark single) (tagged A mark single) price
  intro n x
  obtain ⟨_,bound,hit⟩ := prepared A mark x (p n) single
  exact Pad.Prefix.simulate (implements A mark single) (fun _ => rfl) (fun _ => rfl)
    hit bound (ok n x)

theorem double_seed : CanSeed (fun n => n+n) := by
  have base : CanSeed (fun n => n*2) := ((empty_seed.grow true).grow true).grow false
  refine ⟨Poly.variableN.add Poly.variableN,?_⟩
  intro Q Γ A mark t F cost ok
  apply base.2 A mark cost
  intro n x
  exact (congrArg (fun k => Outcome A (march A (seed A mark x k) (t n)) (F n x))
    (Nat.mul_two n)).mpr (ok n x)

theorem pull (h : InE F) : InE (Transfer.preimage F (fun n => n)) := by
  obtain ⟨_,_,A,c,d,ok⟩ := h
  have rate : ExpBound (fun n => 2^(c*scale n+d)) := by
    refine ⟨c*6,d,?_⟩
    intro n
    change 2^(c*scale n+d) ≤ _
    rw [six,reassociate]
    exact Nat.le_refl _
  have work := Triples.works A ok (fun n => n)
  exact double_seed.2 _ _ (rate.add (ExpBound.constant 1))
    (padded_seed _ _ work)

theorem timed (M : Machine Q Γ) : InE (fun n x => M.result x (2^n) = true) := by
  have pos := Nat.zero_lt_succ 0
  let p := fun n : Nat => 2^(n/1)
  have ptime : ExpBound p := ExpBound.div_power pos
  have one := ExpBound.constant 1
  have width := ExpBound.input.add ptime
  have time : ExpBound (fun n => Clocked.timeout n (p n)) :=
    ((((one.add width).add one).add width).add one).mul (ptime.add one)
  have prep := width.compose ((Poly.constant 7).mul
    ((Poly.variableN.add (.constant 1)).power 2))
  have run := ExPad.quadratic_decides pos _ _ (Clocked.works M p)
  apply (InE.of_decides _ (prep.add time) run).change
  intro n x
  have eq : n/1 = n := ExPad.div_count (r := 0) pos (Nat.one_mul n).symm
  change (M.result x (2^n) = true ↔ M.result x (2^(n/1)) = true)
  rw [eq]

end PNP.Pure.Tape.Peak.Obstruction

#print axioms PNP.Pure.Tape.Peak.Obstruction.empty_seed
#print axioms PNP.Pure.Tape.Peak.Obstruction.CanSeed.grow
#print axioms PNP.Pure.Tape.Peak.Obstruction.double_seed
#print axioms PNP.Pure.Tape.Peak.Obstruction.pull
#print axioms PNP.Pure.Tape.Peak.Obstruction.timed
