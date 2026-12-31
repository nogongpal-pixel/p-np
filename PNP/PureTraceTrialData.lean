import PNP.PureTraceObligation
import PNP.PureBinaryData

/-!
# A local consistency test on the evaluation rows

Each evaluation row starts with six binary fields. Only the row offset,
stride and output displacement matter here. The consistency of the
individual gate evaluations is a separate predicate.
-/

namespace PNP.Pure.Tape.TraceBound.Trial

open PNP.Pure.Tape.Universal

variable {M n R t h i j v q a u b w s base span off : Nat} {z : Word M}

def pins (z : Word M) (n row : Nat) : Input (Pin n) :=
  fun p => Lift.stream z (row + (p.1.val * (n+1) + p.2.val))

def row (base span r : Nat) := base + r*span

def shift (n base span r d : Nat) := row base span r + d*(n+1)

def numberAt (z : Word M) (n start : Nat) :=
  value (Binary.a z start n)

def small (z : Word M) (s n k : Nat) :=
  numberAt z n (Binary.slot s n k)

def point (z : Word M) (n base span r d : Nat) :=
  numberAt z n (shift n base span r d)

def resultAt (z : Word M) (base span off r : Nat) :=
  Lift.stream z (row base span r + off)

def view (z : Word M) (R : Nat) : Data where
  program := fun d q a u b w => Lift.stream z (3 * spot R d q a u b w + 1)
  input := fun i => Lift.stream z (3*i+1)
  cert := fun _ _ _ _ _ _ => false

def Fits (d : Request) (z0 : Nat) (f : Nat → Nat) :=
  f 0 = d.tag ∧ f 1 = d.time ∧ f 2 = d.index ∧ f 3 = d.symbol ∧ f 4 = z0 ∧ f 5 = z0

def Reads (p : Nat → Nat → Nat) (l : Labels) (n t h i j : Nat) :=
  ∀ r, r < 15 → Fits (ask l n t h i j r) l.zero (p r)

def Ready (n t h i j : Nat) :=
  t < 2^n ∧ h ≤ 2^n ∧ i ≤ 2^n ∧ j ≤ 2^n

def FirstBlank (f : Nat → Nat) (n i : Nat) :=
  ∀ k, k < n → i ≠ f k ∧ i ≠ f (n+k)

def Shifted (z0 h w j : Nat) :=
  (w = 0 ∧ ((h = z0 ∧ j = z0) ∨ j+1 = h)) ∨
  (w = 1 ∧ j = h) ∨ (w = 2 ∧ h+1 = j)

def Local (d : Data) (o : Nat → Bool) (f : Nat → Nat) (p : Nat → Nat → Nat)
    (n v q a u b w : Nat) :=
  Ready n (p 6 1) (p 6 2) (p 5 2) (p 11 2) →
  Reads p (labels f n v q a u b) n (p 6 1) (p 6 2) (p 5 2) (p 11 2) →
    Rule d o v q a u b w (FirstBlank f n (p 5 2))
      (Shifted (f 0) (p 6 2) w (p 11 2)) (p 5 2 ≠ p 6 2)

def Checks (z : Word M) (n R s base span off : Nat) :=
  ∀ v, v < n → ∀ q, q ≤ R → ∀ a, a ≤ R → ∀ u, u ≤ R →
  ∀ b, b ≤ R → ∀ w, w ≤ R →
    Local (view z R) (resultAt z base span off) (small z s n)
      (point z n base span) n v q a u b w

def Bounds (n R v q a u b w : Nat) :=
  2 ≤ R ∧ headSize R ≤ n ∧ v < n ∧ q ≤ R ∧ a ≤ R ∧ u ≤ R ∧ b ≤ R ∧ w ≤ R

theorem Bounds.cover (ok : Bounds n R v q a u b w) : R+1 ≤ n :=
  Nat.le_trans (head_long R) ok.2.1

theorem Bounds.three (ok : Bounds n R v q a u b w) : 3 ≤ n :=
  Nat.le_trans (Nat.succ_le_succ ok.1) ok.cover

theorem labels_exact (ok : Bounds n R v q a u b w) (good : Binary.Good z s n) :
    labels (small z s n) n v q a u b = labels id n v q a u b := by
  have low : ∀ k, k ≤ n → small z s n k = k :=
    fun k hk => good k (Nat.le_trans hk (Nat.le_add_right _ _))
  have ofR : ∀ k, k ≤ R → small z s n k = k :=
    fun k hk => low k (Nat.le_trans hk (Nat.le_of_succ_le ok.cover))
  have two : 2 ≤ n := Nat.le_of_succ_le ok.three
  have source : v ≤ n := Nat.le_of_lt ok.2.2.1
  have guess : small z s n (n+v) = n+v := good _ (Nat.add_le_add_left source n)
  unfold labels
  rw [low 0 (Nat.zero_le _),low 1 (Nat.le_of_succ_le two),low 2 two,low 3 ok.three,
    low v source,guess,ofR q ok.2.2.2.1,ofR a ok.2.2.2.2.1,
    ofR u ok.2.2.2.2.2.1,ofR b ok.2.2.2.2.2.2.1]
  rfl

theorem first_blank (good : Binary.Good z s n) :
    FirstBlank (small z s n) n i ↔ n+n ≤ i := by
  have front : ∀ k, k < n → small z s n k = k :=
    fun k hk => good _ (Nat.le_trans (Nat.le_of_lt hk) (Nat.le_add_right _ _))
  have back : ∀ k, k < n → small z s n (n+k) = n+k :=
    fun k hk => good _ (Nat.add_le_add_left (Nat.le_of_lt hk) _)
  constructor
  · intro miss
    apply Nat.le_of_not_lt
    intro low
    if early : i < n then
      exact (miss i early).1 (front _ early).symm
    else
      obtain ⟨k,eq⟩ := Nat.le.dest (Nat.le_of_not_lt early)
      subst i
      have hk := Nat.lt_of_add_lt_add_left low
      exact (miss _ hk).2 (back _ hk).symm
  · intro high k hk
    refine ⟨?_,?_⟩
    · rw [front _ hk]
      exact (Nat.ne_of_lt (Nat.lt_of_lt_of_le hk
        (Nat.le_trans (Nat.le_add_right _ _) high))).symm
    · rw [back _ hk]
      exact (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk n) high)).symm

theorem twice (n : Nat) : n+n ≤ 2^n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases n with
    | zero => exact Nat.le_refl _
    | succ n =>
      have two : 2 ≤ 2^(n+1) := Nat.pow_le_pow_right (Nat.zero_lt_succ 1) (Nat.succ_pos n)
      rw [Nat.succ_add, Nat.pow_succ, Nat.mul_two]
      exact Nat.add_le_add ih two

end PNP.Pure.Tape.TraceBound.Trial

#print axioms PNP.Pure.Tape.TraceBound.Trial.Bounds.cover
#print axioms PNP.Pure.Tape.TraceBound.Trial.Bounds.three
#print axioms PNP.Pure.Tape.TraceBound.Trial.labels_exact
#print axioms PNP.Pure.Tape.TraceBound.Trial.first_blank
#print axioms PNP.Pure.Tape.TraceBound.Trial.twice
