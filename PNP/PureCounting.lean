import PNP.PureSharing

/-!
# Counting thresholds with an explicit gate bound

An entire row of thresholds is made available by binding it once. Mask
bits can be arbitrary signals. Their costs are charged once per occurrence.
-/

namespace PNP.Pure

variable {W X I : Type} {e : X → Input W} {u : X → Bool} {k b : Nat}

theorem Real.range (n : Nat) (g : Nat → X → Bool)
    (each : ∀ i, i < n → Real e (g i) k)
    (use : ∀ {V : Type} (e' : X → Input V), Lifts e e' →
      (∀ i, i < n → Real e' (g i) 0) → Real e' u b) :
    Real e u (b + k*n) := by
  induction n generalizing W with
  | zero => exact use e (fun r => r) (fun _ h => False.elim (Nat.not_lt_zero _ h))
  | succ n ih =>
    have tail : Real (supply e (g n)) u (b + k*n) :=
      ih (fun j hj => (each j (Nat.lt_succ_of_lt hj)).lift _)
        (fun e' hfree provided =>
          use e' (fun r => hfree (r.lift _)) (fun j hj =>
            (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj)).elim (provided j) (fun eq =>
              eq.symm ▸ (show Real e' (g n) 0 from hfree (Real.pin _ none)))))
    exact ((each n (Nat.lt_succ_self _)).bind tail).weaken (Nat.le_of_eq (Nat.add_assoc b _ k))

def count (g : I → Bool) : List I → Nat
  | [] => 0
  | i :: is => count g is + bit (g i)

theorem bit_cap (u : Bool) : bit u ≤ 1 :=
  match u with
  | true => Nat.le_refl _
  | false => Nat.zero_le _

theorem count_cap (g : I → Bool) (l : List I) : count g l ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons i l ih => exact Nat.add_le_add ih (bit_cap _)

def atLeast (t r : Nat) := decide (t ≤ r)

theorem counted {t r : Nat} : atLeast t r = true ↔ t ≤ r := truth _

theorem new_bit (j r : Nat) (b : Bool) :
    (atLeast (j+1) r || (b && atLeast j r)) = atLeast (j+1) (r + bit b) :=
  bool_agree <| ((or_bit _ _).symm.trans <|
    Iff.intro
      (fun h => h.elim
        (fun old => counted.mpr (Nat.le_trans (counted.mp old) (Nat.le_add_right _ _)))
        (fun pair =>
          have p := (and_bit _ _).mpr pair
          counted.mpr (p.1.symm ▸ (show j+1 ≤ r + bit true from Nat.succ_le_succ (counted.mp p.2)))))
      (fun good =>
        match b with
        | false => .inl good
        | true => .inr ((and_bit _ _).mp
          ⟨rfl, counted.mpr (Nat.le_of_succ_le_succ (counted.mp good))⟩)))

def threshold (l : List I) (g : I → X → Bool) (t : Nat) (x : X) :=
  atLeast t (count (fun i => g i x) l)

theorem Real.row (i : I) (l : List I) (g : I → X → Bool) (m : Nat)
    (pin : Real e (g i) 0)
    (old : ∀ t, t < m → Real e (threshold l g t) 0) (t : Nat) (lt : t < m) :
    Real e (threshold (i :: l) g t) 2 :=
  match t with
  | 0 => (Real.lit e true).agree fun _ => (counted.mpr (Nat.zero_le _)).symm
  | j+1 =>
    have here := old (j+1) lt
    have prev := old j (Nat.lt_of_succ_lt lt)
    (Real.gate .either here (Real.gate .both pin prev)).agree fun _ => new_bit _ _ _

theorem Real.table (l : List I) (g : I → X → Bool) (m : Nat)
    (each : ∀ i ∈ l, Real e (g i) 0)
    (use : ∀ {V : Type} (e' : X → Input V), Lifts e e' →
      (∀ j, j < m → Real e' (threshold l g j) 0) → Real e' u b) :
    Real e u (b + 2*m*l.length) := by
  induction l generalizing b with
  | nil =>
    exact use e (fun r => r) (fun j _ => .lit _ (atLeast j 0))
  | cons i l ih =>
    have step : Real e u (b + 2*m + 2*m*l.length) :=
      ih (fun j hj => each j (.tail i hj))
        (fun e' lift old =>
          Real.range m (threshold (i::l) g)
            (Real.row i l g m (lift (each i (.head _))) old)
            (fun e'' lift' ready => use e'' (fun r => lift' (lift r)) ready))
    have reorder : b + 2*m + 2*m*l.length = b + 2*m*(l.length+1) :=
      (Nat.add_assoc b _ _).trans (congrArg (Nat.add b) (Nat.add_comm (2*m) _))
    exact step.weaken (Nat.le_of_eq reorder)

def countCost (n k : Nat) := 2*(n+1)*n + k*n

/-- A threshold of a list of signals, each available at budget k. -/
theorem Real.threshold (l : List I) (g : I → X → Bool)
    (each : ∀ i ∈ l, Real e (g i) k) (t : Nat) :
    Real e (Pure.threshold l g t) (countCost l.length k) :=
  Real.list l g each fun e' _ pins =>
    (Nat.lt_or_ge l.length t).elim
      (fun outside => (Real.lit e' false).agree fun x =>
        (Bool.eq_false_iff.mpr fun h => Nat.not_le_of_lt outside
          (Nat.le_trans (counted.mp h) (count_cap (fun i => g i x) l))).symm)
      (fun inside =>
        (Real.table l g (l.length+1) (b := 0) pins
          (fun _ _ row => row t (Nat.lt_succ_of_le inside))).weaken
          (Nat.le_of_eq (Nat.zero_add _)))

end PNP.Pure

#print axioms PNP.Pure.Real.table
#print axioms PNP.Pure.Real.threshold
