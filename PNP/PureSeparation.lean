import PNP.PureLayer
import PNP.PureBands

/-!
# A separator for each interval of bounded span

Glue two overlapping intervals of the same span by clearing each input
in turn. Monotonicity of the target is used on both kinds of support.
Every size bound counts gates in the shared-wire model.
-/

namespace PNP.Pure

variable {W : Type} {l : List W} {f : Input W → Prop}
    {g h : Input W → Bool} {a b k s : Nat}

def Increasing (f : Input W → Prop) := ∀ x y, Sub x y → f x → f y

def Solves (p : Program W) (f : Input W → Prop) : Prop :=
  ∀ x, f x ↔ output p x = true

def Easy (l : List W) (f : Input W → Prop) (a b k : Nat) :=
  ∃ g, Fits k g ∧ Separator (weight l) f a b g

theorem Fits.both (u : Fits k g) (v : Fits s h) :
    Fits (k+s+1) (fun x => g x && h x) :=
  (Real.gate .both u.real v.real).fits

theorem Fits.either (u : Fits k g) (v : Fits s h) :
    Fits (k+s+1) (fun x => g x || h x) :=
  (Real.gate .either u.real v.real).fits

theorem covered (x y : Input W) (l : List W)
    (all : ∀ i, x i = false → y i = true) :
    l.length ≤ weight l x + weight l y := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons i l ih =>
    have add : 1 ≤ bit (x i) + bit (y i) :=
      match hx : x i with
      | true => Nat.le_add_right _ _
      | false =>
        have eq := all i hx
        eq.symm ▸ (show 1 ≤ bit false + bit true from Nat.le_refl 1)
    exact Nat.le_trans (Nat.add_le_add ih add)
      (Nat.le_of_eq (Nat.add_add_add_comm _ _ _ _))

theorem disjoint (x y : Input W) (l : List W)
    (apart : ∀ i, x i = true → ¬ y i = true) :
    weight l x + weight l y ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons i l ih =>
    have add : bit (x i) + bit (y i) ≤ 1 :=
      match hx : x i with
      | true =>
        have eq := Bool.eq_false_iff.mpr (apart i hx)
        eq.symm ▸ (show bit true + bit false ≤ 1 from Nat.le_refl 1)
      | false =>
        Nat.le_trans (Nat.le_of_eq (Nat.zero_add (bit (y i)))) (bit_cap _)
    exact Nat.le_trans
      (Nat.le_of_eq (Nat.add_add_add_comm (weight l x) (bit (x i)) (weight l y) (bit (y i))))
      (Nat.add_le_add ih add)

variable [DecidableEq W] (D : Index W)

def baseCost (n s : Nat) := cutCost n + (cutCost n + layerCost n s + 1) + 1

theorem base_easy (p : Program W) (computes : Solves p f) (a : Nat) :
    Easy D.items f a a (baseCost D.items.length p.size) :=
  (on_layer D p a).elim fun _ hu =>
    ⟨_, (weight_cut D.items (a+1)).either ((weight_cut D.items a).both hu.1),
      fun x yes le => (or_bit _ _).mp <| (Nat.lt_or_eq_of_le le).elim
        (fun lt => .inl (counted.mpr lt))
        (fun eq => .inr ((and_bit _ _).mp
          ⟨counted.mpr le, (hu.2 x eq.symm).trans ((computes x).mp yes)⟩)),
      fun x no hit => ((or_bit _ _).mpr hit).elim
        (fun big => counted.mp big)
        (fun both =>
          have pair := (and_bit _ _).mpr both
          Nat.lt_of_le_of_ne (counted.mp pair.1) fun eq =>
            no ((computes x).mpr ((hu.2 x eq.symm).symm.trans pair.2)))⟩

def erasures (g : Input W → Bool) (x : Input W) (i : W) := g (clear i x)

def lifted (g : Input W → Bool) (t : Nat) (x : Input W) :=
  atLeast t (weight D.items (erasures g x))

theorem lifted_size (h : Fits k g) (t : Nat) :
    Fits (countCost D.items.length k) (lifted D g t) :=
  (Real.threshold D.items (fun i x => g (clear i x))
    (fun i _ => (clear_size h i).real) t).fits

theorem cancel_le {j r t : Nat} (h : j+r ≤ j+t) : r ≤ t :=
  Nat.le_of_lt_succ (Nat.lt_of_add_lt_add_left
    (show j+r < j+(t+1) from Nat.lt_succ_of_le h))

theorem lifted_yes {x : Input W} {t : Nat}
    (cut : Separator (weight D.items) f a b g)
    (mono : Increasing f) (split : D.items.length = a + t)
    (yes : f x) (eq : a = weight D.items x) :
    lifted D g t x = true :=
  have good : ∀ i, x i = false → erasures g x i = true :=
    fun i off =>
      have size := clear_count D.items x i D.unique (D.all i)
      have kept : weight D.items (clear i x) = weight D.items x :=
        (show weight D.items (clear i x) + bit false = weight D.items x from off ▸ size)
      cut.1 _ (mono _ _ (missing off) yes) (Nat.le_of_eq (eq.trans kept.symm))
  have total := covered x (erasures g x) D.items good
  counted.mpr (cancel_le (j := a)
    (Nat.le_trans (Nat.le_of_eq split.symm) (eq.symm ▸ total)))

theorem lifted_no {x : Input W} {t : Nat}
    (cut : Separator (weight D.items) f a b g)
    (mono : Increasing f) (ab : a ≤ b) (split : D.items.length = a + t)
    (no : ¬ f x) (eq : b+1 = weight D.items x) :
    ¬ lifted D g t x = true :=
  have apart : ∀ i, x i = true → ¬ erasures g x i = true :=
    fun i onBit hit =>
      have size := clear_count D.items x i D.unique (D.all i)
      have dec : weight D.items (clear i x) + 1 = b+1 :=
        (show weight D.items (clear i x) + bit true = weight D.items x from onBit ▸ size).trans
          eq.symm
      have large := cut.2 _ (fun h => no (mono _ _ (clear_sub i x) h)) hit
      Nat.ne_of_lt large (Nat.succ.inj dec).symm
  have total := disjoint x (erasures g x) D.items apart
  fun hit =>
    have lower : a+t < weight D.items x + weight D.items (erasures g x) :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_right
        (Nat.lt_of_le_of_lt ab (Nat.lt_of_succ_le (Nat.le_of_eq eq))) t)
        (Nat.add_le_add_left (counted.mp hit) _)
    Nat.not_le_of_lt lower (Nat.le_trans total (Nat.le_of_eq split))

def nextCost (n m : Nat) := m + (m + countCost n m + 1) + 1

theorem extend_easy (mono : Increasing f) (ab : a ≤ b) (an : a ≤ D.items.length)
    (left : Easy D.items f a b k) (right : Easy D.items f (a+1) (b+1) k) :
    Easy D.items f a (b+1) (nextCost D.items.length k) :=
  (difference an).elim fun t split =>
    left.elim fun _ lo => right.elim fun _ hi =>
      ⟨_, lo.1.both (hi.1.either (lifted_size D lo.1 t)),
       fun x yes ge => (and_bit _ _).mp
         ⟨lo.2.1 x yes ge, (or_bit _ _).mp <| (Nat.lt_or_eq_of_le ge).elim
           (fun lt => .inl (hi.2.1 x yes lt))
           (fun eq => .inr (lifted_yes D lo.2 mono split yes eq))⟩,
       fun x no hit =>
         have pair := (and_bit _ _).mpr hit
         ((or_bit _ _).mpr pair.2).elim (hi.2.2 x no) fun h =>
           Nat.lt_of_le_of_ne (lo.2.2 x no pair.1) fun eq =>
             lifted_no D lo.2 mono ab split no eq h⟩

def bandCost (n s : Nat) : Nat → Nat
  | 0 => baseCost n s
  | d+1 => nextCost n (bandCost n s d)

omit [DecidableEq W] in
theorem Easy.weaken (h : Easy l f a b k) (le : k ≤ s) : Easy l f a b s :=
  h.elim fun g hg => ⟨g, hg.1.weaken le, hg.2⟩

theorem narrow (p : Program W) (computes : Solves p f)
    (mono : Increasing f) (d : Nat)
    (ab : a ≤ b) (bn : b ≤ D.items.length) (span : b ≤ a+d) :
    Easy D.items f a b (bandCost D.items.length p.size d) := by
  induction d generalizing a b with
  | zero =>
    exact (Nat.le_antisymm ab span) ▸ base_easy D p computes a
  | succ d ih =>
    cases b with
    | zero =>
      exact (ih ab bn (Nat.zero_le _)).weaken
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))
    | succ b =>
      exact (Nat.lt_or_eq_of_le ab).elim
        (fun lt =>
          have ab' := Nat.le_of_lt_succ lt
          have span' : b ≤ a+d := Nat.le_of_succ_le_succ span
          have upper : b+1 ≤ (a+1)+d := Nat.le_trans (Nat.succ_le_succ span')
            (Nat.le_of_eq (Nat.succ_add a d).symm)
          extend_easy D mono ab' (Nat.le_trans ab bn)
            (ih ab' (Nat.le_trans (Nat.le_succ _) bn) span')
            (ih lt bn upper))
        (fun eq =>
          have small : b+1 ≤ a+d := Nat.le_trans (Nat.le_of_eq eq.symm) (Nat.le_add_right _ _)
          (ih ab bn small).weaken (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)))

omit [DecidableEq W] in
theorem next_mono (n : Nat) (h : k ≤ s) : nextCost n k ≤ nextCost n s :=
  have sub : countCost n k ≤ countCost n s :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
  Nat.succ_le_succ (Nat.add_le_add h (Nat.succ_le_succ (Nat.add_le_add h sub)))

omit [DecidableEq W] in
theorem band_mono (n d : Nat) (h : k ≤ s) : bandCost n k d ≤ bandCost n s d := by
  induction d with
  | zero =>
    have sub : layerCost n k ≤ layerCost n s :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _
    exact Nat.succ_le_succ (Nat.add_le_add_left (Nat.succ_le_succ (Nat.add_le_add_left sub _)) _)
  | succ _ ih => exact next_mono n ih

def probeCost (n s d : Nat) := cutCost n + bandCost n s d

def weight_stat (l : List W) (s d : Nat) :
    Statistic W (probeCost l.length s d) l.length :=
  ⟨weight l, fun v => count_cap v l, fun t =>
    (weight_cut l t).weaken (Nat.le_add_right _ _)⟩

/-- This bound makes no restriction on the number of negations. -/
theorem general_bound {A B : Batch W} {loss : Nat} (d : Nat)
    (p : Program W) (cost : p.size ≤ s) (computes : Solves p f) (mono : Increasing f)
    (trace : Trace (probeCost D.items.length s d) f A B k loss) (small : loss < A.length) :
    k*(d+1) ≤ D.items.length :=
  short_bands (weight_stat D.items s d)
    (fun _ _ ab bn width =>
      (narrow D p computes mono d ab bn width).weaken
        (Nat.le_trans (band_mono _ _ cost) (Nat.le_add_left _ _)))
    trace small

end PNP.Pure

#print axioms PNP.Pure.extend_easy
#print axioms PNP.Pure.narrow
#print axioms PNP.Pure.general_bound
