import PNP.PureMass

/-!
# Repeated comparisons on a single weight layer

A complement is needed only on the two samples. A circuit may therefore
implement it by the fixed-layer simulation. Equality of lengths then
reverses the comparison with no additional loss.
-/

namespace PNP.Pure.Cycle

open Tape

variable {n s i k e : Nat} {B C : Batch (Fin n)} {f : Word n → Prop}

def wt (x : Word n) : Nat := weight (positions n) x

def On (i : Nat) (B : Batch (Fin n)) := ∀ x ∈ B, wt x = i

def extra (n s : Nat) := s + layerCost n (s+1)

theorem not_on {g : Word n → Bool} (fit : Fits s g) (i : Nat) :
    ∃ h, Fits (extra n s) h ∧ ∀ x, wt x = i → h x = !(g x) := by
  obtain ⟨p, size, eq⟩ := (Run.real fit.real).negate
  obtain ⟨h, fits, on⟩ := on_layer (index n) p i
  have cost : layerCost (positions n).length p.size ≤ layerCost n (s+1) :=
    Nat.le_trans (Nat.le_of_eq (congrArg (fun j => layerCost j p.size) (positions_length n)))
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 size) _)
  exact ⟨h, fits.weaken (Nat.le_trans cost (Nat.le_add_left _ _)),
    fun x hx => (on x hx).trans (eq x)⟩

theorem flipped {g h : Word n → Bool} (layer : On i B)
    (flip : ∀ x, wt x = i → h x = !(g x)) :
    hits B h = Cone.misses B g := by
  induction B with
  | nil => rfl
  | cons x xs ih =>
    exact add_eq (ih (fun y hy => layer y (.tail _ hy)))
      (congrArg bit (flip x (layer x (.head _))))

theorem reverse_step (src : On i B) (dst : On i C) (len : B.length = C.length)
    (step : Within (extra n s) B C e) : Within s C B e := by
  intro g fit
  obtain ⟨h, size, flip⟩ := not_on fit i
  have rev : Cone.misses B g ≤ Cone.misses C g + e :=
    Nat.le_trans (Nat.le_of_eq (flipped src flip).symm) <|
      Nat.le_trans (step h size) (Nat.add_le_add_right (Nat.le_of_eq (flipped dst flip)) _)
  have eq : Cone.misses C g + hits C g = hits B g + Cone.misses B g :=
    (Nat.add_comm _ _).trans <| (Cone.partition C g).trans
      (len.symm.trans (Cone.partition B g).symm)
  exact cancel_le (Nat.le_trans (Nat.le_of_eq eq) <|
    Nat.le_trans (Nat.add_le_add_left rev _) <|
    Nat.le_of_eq ((Nat.add_assoc _ _ _).symm.trans <|
      (add_eq (Nat.add_comm _ _) rfl).trans (Nat.add_assoc _ _ _)))

theorem repeat_pair (good : Cone.Yes f B) (bad : Cone.No f C)
    (there : Within s B C e) (back : Within s C B e) (k : Nat) :
    Trace s f B B k ((k+k)*e) := by
  induction k with
  | zero => exact (Nat.zero_mul e).symm ▸ (Trace.start : Trace s f B B 0 0)
  | succ k ih =>
    have turn := (ih.drop there good bad).move back
    have eq : (k+1+(k+1))*e = ((k+k)*e + e) + e :=
      (congrArg (fun r => r*e) (twice_step k)).trans <|
        (Nat.succ_mul _ _).trans (add_eq (Nat.succ_mul _ _) rfl)
    exact eq.symm ▸ turn

def PairAt (s k : Nat) (f : Word n → Prop) :=
  ∃ (i : Nat) (B C : Batch (Fin n)) (e : Nat),
    On i B ∧ On i C ∧ B.length = C.length ∧ Cone.Yes f B ∧ Cone.No f C ∧
    Within s B C e ∧ Within s C B e ∧ (k+k)*e < B.length

theorem two_way (src : On i B) (dst : On i C) (len : B.length = C.length)
    (good : Cone.Yes f B) (bad : Cone.No f C)
    (step : Within (extra n s) B C e) (small : (k+k+1)*e < B.length) :
    PairAt s k f :=
  ⟨i, B, C, e, src, dst, len, good, bad,
    fun g fit => step g (fit.weaken (Nat.le_add_right _ _)), reverse_step src dst len step,
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ _)) small⟩

theorem long_at {F : Family} {d : Nat} (h : PairAt s k (F n))
    (length : n < k*(d+1)) : LongAt F d s n := by
  obtain ⟨_, B, _, e, _, _, _, good, bad, there, back, small⟩ := h
  exact ⟨B, B, k, (k+k)*e, repeat_pair good bad there back k, small, length⟩

theorem poly_extra {p : Nat → Nat} (hp : Poly p) : Poly (fun n => extra n (p n)) :=
  hp.add (hp.add (.constant 1)).layer

end PNP.Pure.Cycle

#print axioms PNP.Pure.Cycle.not_on
#print axioms PNP.Pure.Cycle.reverse_step
#print axioms PNP.Pure.Cycle.two_way
#print axioms PNP.Pure.Cycle.repeat_pair
#print axioms PNP.Pure.Cycle.long_at
