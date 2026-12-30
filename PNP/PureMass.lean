import PNP.PureCones

/-!
# A local obstruction for marked steps, including unequal sample sizes

For a normalized step, the mass covered by each of two independent
certificate lists is at most the directed comparison error. A complete
cover of either side is impossible even without normalization if the
prefix has enough remaining mass.
-/

namespace PNP.Pure.Cone

open Tape

variable {W : Type} {s k loss e n : Nat}

theorem full {g : Input W → Bool} (A : Batch W) (h : ∀ x ∈ A, g x = true) :
    hits A g = A.length := by
  induction A with
  | nil => rfl
  | cons x xs ih =>
    exact add_eq (ih (fun y mem => h y (.tail _ mem))) (congrArg bit (h x (.head _)))

theorem empty {g : Input W → Bool} (A : Batch W) (h : ∀ x ∈ A, g x = true → False) :
    hits A g = 0 := by
  induction A with
  | nil => rfl
  | cons x xs ih =>
    exact add_eq (ih (fun y mem => h y (.tail _ mem)))
      (congrArg bit (Bool.eq_false_iff.mpr (h x (.head _))))

def misses (A : Batch W) (g : Input W → Bool) := hits A (fun x => !(g x))

theorem partition (A : Batch W) (g : Input W → Bool) :
    hits A g + misses A g = A.length := by
  induction A with
  | nil => rfl
  | cons x xs ih =>
    have one : bit (g x) + bit (!(g x)) = 1 := by
      cases g x <;> rfl
    have group : ∀ a b c d : Nat, (a+b)+(c+d) = (a+c)+(b+d) :=
      fun a b c d => (Nat.add_assoc _ _ _).symm.trans
        ((congrArg (fun m => m+d) (Nat.add_right_comm a b c)).trans (Nat.add_assoc _ _ _))
    exact (group _ _ _ _).trans (add_eq ih one)

theorem size_step {X Y : Batch W} (h : Within s X Y e) : X.length ≤ Y.length + e :=
  let g := fun _ : Input W => true
  have fits : Fits s g := ⟨0, Nat.zero_le _, .lit true⟩
  have a := hits_all (g := g) X fun _ => rfl
  have b := hits_all (g := g) Y fun _ => rfl
  Nat.le_trans (Nat.le_of_eq a.symm)
    (Nat.le_trans (h g fits) (Nat.add_le_add_right (Nat.le_of_eq b) e))

theorem size_prefix {f : Input W → Prop} {A B : Batch W}
    (tr : Trace s f A B k loss) : A.length ≤ B.length + loss := by
  induction tr with
  | start => exact Nat.le_refl _
  | move _ step ih => exact charge ih (size_step step)
  | drop _ step _ _ ih => exact charge ih (size_step step)

variable {f : Word n → Prop} {A B C : Batch (Fin n)}

def Yes (f : Word n → Prop) (B : Batch (Fin n)) := ∀ x ∈ B, f x

def No (f : Word n → Prop) (B : Batch (Fin n)) := ∀ x ∈ B, ¬ f x

theorem positive_mass (mono : Increasing f) (step : Within s B C e) (bad : No f C)
    (P : Batch (Fin n)) (valid : Yes f P) (cost : budget n P.length ≤ s) :
    hits B (positive P) ≤ e :=
  have zero : hits C (positive P) = 0 :=
    empty C fun x hx h => ((positive_iff P x).mp h).elim fun a pair =>
      bad x hx (mono a x pair.2 (valid a pair.1))
  Nat.le_trans (step (positive P) ⟨_, cost, positive_test P⟩)
    (Nat.le_of_eq ((congrArg (fun m => m+e) zero).trans (Nat.zero_add _)))

theorem is_true {b : Bool} (h : b = false → False) : b = true :=
  match b with
  | true => rfl
  | false => False.elim (h rfl)

theorem negative_count (mono : Increasing f) (step : Within s B C e) (good : Yes f B)
    (N : Batch (Fin n)) (valid : No f N) (cost : budget n N.length ≤ s) :
    B.length ≤ hits C (negative N) + e :=
  have all : hits B (negative N) = B.length :=
    full B fun x hx => is_true fun h =>
      ((negative_iff N x).mp h).elim fun a pair =>
        valid a pair.1 (mono x a pair.2 (good x hx))
  Nat.le_trans (Nat.le_of_eq all.symm) (step (negative N) ⟨_, cost, negative_test N⟩)

theorem negative_mass (mono : Increasing f) (step : Within s B C e) (good : Yes f B)
    (N : Batch (Fin n)) (valid : No f N) (cost : budget n N.length ≤ s) :
    B.length + misses C (negative N) ≤ C.length + e :=
  have le := negative_count mono step good N valid cost
  have eq := (Nat.add_right_comm (hits C (negative N)) e (misses C (negative N))).trans
    (congrArg (fun m => m + e) (partition C (negative N)))
  Nat.le_trans (Nat.add_le_add_right le _) (Nat.le_of_eq eq)

theorem normalized (mono : Increasing f) (step : Within s B C e) (good : Yes f B)
    (bad : No f C) (norm : B.length = C.length)
    (P N : Batch (Fin n)) (pos : Yes f P) (neg : No f N)
    (costP : budget n P.length ≤ s) (costN : budget n N.length ≤ s) :
    hits B (positive P) ≤ e ∧ misses C (negative N) ≤ e :=
  ⟨positive_mass mono step bad P pos costP, cancel_le
    (Nat.le_trans (negative_mass mono step good N neg costN)
      (Nat.add_le_add_right (Nat.le_of_eq norm.symm) _))⟩

def PosCover (P B : Batch (Fin n)) :=
  ∀ x ∈ B, ∃ a ∈ P, Sub a x

def NegCover (N C : Batch (Fin n)) :=
  ∀ x ∈ C, ∃ a ∈ N, Sub x a

def Broad (s : Nat) (f : Word n → Prop) (B C : Batch (Fin n)) :=
  (∀ P, Yes f P → PosCover P B → s < budget n P.length) ∧
  (∀ N, No f N → NegCover N C → s < budget n N.length)

theorem live (prefixTrace : Trace s f A B k loss) (low : loss + e < A.length) :
    e < B.length :=
  Nat.lt_of_not_ge fun le =>
    Nat.not_le_of_lt low (Nat.le_trans (size_prefix prefixTrace)
      (Nat.le_trans (Nat.add_le_add_right le loss) (Nat.le_of_eq (Nat.add_comm e loss))))

theorem broad (mono : Increasing f) (step : Within s B C e)
    (good : Yes f B) (bad : No f C) (low : e < B.length) : Broad s f B C :=
  ⟨fun P pos cover => Nat.lt_of_not_ge fun cost =>
    have all : hits B (positive P) = B.length :=
      full B fun x hx => (positive_iff _ _).mpr (cover x hx)
    Nat.not_le_of_lt low
      (Nat.le_trans (Nat.le_of_eq all.symm) (positive_mass mono step bad P pos cost)),
   fun N neg cover => Nat.lt_of_not_ge fun cost =>
    have none : hits C (negative N) = 0 :=
      empty C fun x hx hit =>
        Bool.noConfusion (hit.symm.trans ((negative_iff _ _).mpr (cover x hx)))
    Nat.not_le_of_lt low (Nat.le_trans (negative_count mono step good N neg cost)
      (Nat.le_of_eq ((congrArg (fun m => m + e) none).trans (Nat.zero_add e))))⟩

theorem each_drop (mono : Increasing f) (prev : Trace s f A B k loss)
    (step : Within s B C e) (good : Yes f B) (bad : No f C)
    (low : loss + e < A.length) : Broad s f B C :=
  broad mono step good bad (live prev low)

theorem supports (good : Yes f B) (bad : No f C) (h : Broad s f B C) :
    s < budget n B.length ∧ s < budget n C.length :=
  ⟨h.1 B good (fun x hx => ⟨x, hx, fun _ => id⟩),
   h.2 C bad (fun x hx => ⟨x, hx, fun _ => id⟩)⟩

def Obstruction (s : Nat) (f : Word n → Prop) :=
  ∃ B C e, Yes f B ∧ No f C ∧ Within s B C e ∧ e < B.length ∧ Broad s f B C

theorem from_trace (mono : Increasing f) (tr : Trace s f A B k loss)
    (mark : 0 < k) (low : loss < A.length) : Obstruction s f := by
  induction tr with
  | start => exact False.elim (Nat.lt_irrefl _ mark)
  | move _ _ ih =>
    exact ih mark (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) low)
  | drop prev step good bad _ =>
    exact ⟨_, _, _, good, bad, step, live prev low,
      each_drop mono prev step good bad low⟩

theorem weaken {t : Nat} (h : Obstruction s f) (le : t ≤ s) : Obstruction t f :=
  h.elim fun B h₁ => h₁.elim fun C h₂ => h₂.elim fun e cert =>
    ⟨B, C, e, cert.1, cert.2.1,
      fun g fit => cert.2.2.1 g (fit.weaken le), cert.2.2.2.1,
      fun P pos cover => Nat.lt_of_le_of_lt le (cert.2.2.2.2.1 P pos cover),
      fun N neg cover => Nat.lt_of_le_of_lt le (cert.2.2.2.2.2 N neg cover)⟩

theorem necessary {F : Family} (mono : ∀ n, Increasing (F n)) (long : Long F)
    {m : Nat → Nat} (poly : Poly m) (start : Nat) :
    ∃ n, start ≤ n ∧ Obstruction (budget n (m n)) (F n) :=
  have bound := (Poly.variableN.add (.constant 1)).mul poly
  long.elim fun d all =>
    bound.eventual.elim fun a h₁ => h₁.elim fun t large =>
    (all a (start+t)).elim fun n claim =>
      have le := Nat.le_trans (Nat.le_add_left _ _) claim.1
      have required : Obstruction (n^a) (F n) :=
        claim.2.elim fun _ p₁ => p₁.elim fun _ p₂ =>
        p₂.elim fun k p₃ => p₃.elim fun _ h =>
          have pos : 0 < k := by
            cases k with
            | zero => exact False.elim (Nat.not_lt_zero n ((Nat.zero_mul (d+1)) ▸ h.2.2))
            | succ _ => exact Nat.zero_lt_succ _
          from_trace (mono n) h.1 pos h.2.1
      ⟨n, Nat.le_trans (Nat.le_add_right _ _) claim.1, weaken required (large n le)⟩

end PNP.Pure.Cone

#print axioms PNP.Pure.Cone.positive_mass
#print axioms PNP.Pure.Cone.negative_mass
#print axioms PNP.Pure.Cone.normalized
#print axioms PNP.Pure.Cone.each_drop
#print axioms PNP.Pure.Cone.supports
#print axioms PNP.Pure.Cone.from_trace
#print axioms PNP.Pure.Cone.necessary
