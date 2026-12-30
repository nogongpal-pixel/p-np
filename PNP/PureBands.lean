import PNP.PurePath

/-!
# Intervals from a trace, without an unbounded search

The statistic carries its bound and the tests for all upper cuts. The
extraction works for any predicate, with no assumption about monotonicity.
-/

namespace PNP.Pure

variable {W : Type} {s k loss e n a b : Nat} {A B : Batch W} {f : Input W → Prop}

structure Statistic (W : Type) (s n : Nat) where
  value : Input W → Nat
  bound : ∀ v, value v ≤ n
  cuts : ∀ t, Fits s (fun v => decide (t ≤ value v))

variable (w : Statistic W s n)

def mass (t : Nat) (A : Batch W) := hits A (fun v => decide (t ≤ w.value v))

def Separator (wt : Input W → Nat) (f : Input W → Prop)
    (a b : Nat) (g : Input W → Bool) :=
  (∀ v, f v → a ≤ wt v → g v = true) ∧
  (∀ v, ¬f v → g v = true → b < wt v)

def Hard (f : Input W → Prop) (a b : Nat) :=
  ∀ g, Fits s g → Separator w.value f a b g → False

inductive Packed (f : Input W → Prop) : Nat → Nat → Prop where
  | empty : Packed f 0 0
  | add {k a b : Nat} : Packed f k a → a ≤ b → Hard w f a b → Packed f (k+1) b

theorem boundary {P : Nat → Prop} (dec : ∀ t, Decidable (P t))
    (ha : P a) (bound : ∀ t, P t → t ≤ n) :
    ∃ b, a ≤ b ∧ P b ∧ ¬P (b+1) := by
  induction n with
  | zero =>
    exact ⟨a, Nat.le_refl _, ha, fun h => Nat.not_lt_zero a (bound _ h)⟩
  | succ n ih =>
    exact match dec (n+1) with
    | .isTrue h =>
      ⟨n+1, bound _ ha, h, fun h' => Nat.not_succ_le_self _ (bound _ h')⟩
    | .isFalse h =>
      ih (fun j hj => Nat.le_of_lt_succ
        (Nat.lt_of_le_of_ne (bound _ hj) fun eq => h (Eq.mp (congrArg P eq) hj)))

theorem mass_step (step : Within s A B e) (a : Nat) :
    mass w a A ≤ mass w a B + e := step _ (w.cuts a)

theorem bounded (A : Batch W) (a : Nat) (live : 0 < mass w a A) : a ≤ n :=
  Nat.le_of_not_lt fun h =>
    have nothing : mass w a A = 0 :=
      hits_none A fun x hx =>
        Nat.not_le_of_lt h (Nat.le_trans ((truth _).mp hx) (w.bound x))
    Nat.lt_irrefl 0 (nothing ▸ live)

theorem hard_step (step : Within s A B e) (yes : ∀ x ∈ A, f x) (no : ∀ x ∈ B, ¬ f x)
    (gap : mass w b.succ B + e < mass w a A) : Hard w f a b :=
  fun g fit sep =>
    have left : mass w a A ≤ hits A g :=
      hits_le A fun x hx hit => sep.1 x (yes x hx) ((truth _).mp hit)
    have right : hits B g ≤ mass w (b+1) B :=
      hits_le B fun x hx hit => (truth _).mpr (sep.2 x (no x hx) hit)
    Nat.not_le_of_lt gap
      (Nat.le_trans left (Nat.le_trans (step g fit) (Nat.add_le_add_right right e)))

theorem survives {r u : Nat} (small : loss < u) (live : u ≤ r + loss) : 0 < r :=
  Nat.lt_of_not_ge fun hz =>
    have smallSum := Nat.add_le_add_right hz loss
    Nat.not_le_of_lt small (Nat.le_trans live
      (Nat.le_trans smallSum (Nat.le_of_eq (Nat.zero_add _))))

theorem gap_of_spent {x y u : Nat} (live : u ≤ x + loss) (spent : ¬ u ≤ y + (loss+e)) :
    y + e < x :=
  Nat.lt_of_not_ge fun bad => spent (charge live bad)

/-- Any surviving integral quantile works. In particular take u = A.length. -/
theorem extract {u : Nat} (trace : Trace s f A B k loss)
    (budget : u ≤ A.length) (small : loss < u) :
    ∃ t, Packed w f k t ∧ u ≤ mass w t B + loss := by
  induction trace with
  | start =>
    have all : mass w 0 A = A.length := hits_all A fun _ => (truth _).mpr (Nat.zero_le _)
    exact ⟨0, .empty, Nat.le_trans budget (Nat.le_of_eq all.symm)⟩
  | @move B C k loss e _ step ih =>
    exact (ih (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) small)).elim fun t h =>
      ⟨t, h.1, charge h.2 (mass_step w step t)⟩
  | @drop B C k loss e _ step yes no ih =>
    exact (ih (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) small)).elim fun a h =>
      have start := charge h.2 (mass_step w step a)
      have choice := boundary (P := fun j => u ≤ mass w j C + (loss+e))
        (fun _ => inferInstance) start
        (fun j hj => bounded w C j (survives small hj))
      choice.elim fun b hb =>
        ⟨b, .add h.1 hb.1 (hard_step w step yes no (gap_of_spent h.2 hb.2.2)), hb.2.1⟩

theorem total {d t : Nat}
    (minWidth : ∀ a b, a ≤ b → b ≤ n → Hard w f a b → a+d ≤ b)
    (p : Packed w f k t) (ht : t ≤ n) : k*d ≤ t := by
  induction p with
  | empty => exact Nat.le_of_eq (Nat.zero_mul d)
  | @add k a b _ ab bad ih =>
    have prev := ih (Nat.le_trans ab ht)
    exact Nat.le_trans (Nat.le_of_eq (Nat.succ_mul k d))
      (Nat.le_trans (Nat.add_le_add_right prev d) (minWidth a b ab ht bad))

theorem capacity {d : Nat}
    (minWidth : ∀ a b, a ≤ b → b ≤ n → Hard w f a b → a+d ≤ b)
    (trace : Trace s f A B k loss) (small : loss < A.length) : k*d ≤ n :=
  (extract w trace (Nat.le_refl _) small).elim fun t h =>
    have ht := bounded w B t (survives small h.2)
    Nat.le_trans (total w minWidth h.1 ht) ht

/-- A useful interface for an explicit family of cheap separators. -/
theorem short_bands {d : Nat}
    (easy : ∀ a b, a ≤ b → b ≤ n → b ≤ a+d → ∃ g, Fits s g ∧ Separator w.value f a b g)
    (trace : Trace s f A B k loss) (small : loss < A.length) : k*(d+1) ≤ n :=
  capacity w (fun a b ab bn hard => Nat.lt_of_not_ge fun narrow =>
    (easy a b ab bn narrow).elim fun g hg => hard g hg.1 hg.2) trace small

end PNP.Pure

#print axioms PNP.Pure.extract
#print axioms PNP.Pure.capacity
#print axioms PNP.Pure.short_bands
