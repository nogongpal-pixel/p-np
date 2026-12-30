import PNP.PureHostile
import PNP.PureHostileWidth

/-!
# The same agreement bounds with no limit on the certificate width

The test program may use a different number of witness bits at each
length, of any finite width. The only cost bound is on its general
gates. It can neither compute the chosen family nor its complement.
-/

namespace PNP.Pure.Hostile

open Tape Balance

variable {n q s : Nat} {g : Word n → Bool} {f : Word n → Prop}

theorem one_more (h : Prepared n) (le : 2*s ≤ budget n) : s+1 ≤ budget n :=
  (Nat.lt_or_ge 0 s).elim
    (fun pos => Nat.le_trans (Nat.add_le_add_left pos s)
      (Nat.le_trans (Nat.le_of_eq (Nat.two_mul s).symm) le))
    (fun zero => Nat.le_trans (Nat.succ_le_succ zero)
      (Nat.le_trans (Nat.zero_lt_succ _) (optimal h.2).1))

theorem no_width_limit (h : Prepared n) (p : Program (Fin (n+q)))
    (cost : 2*p.size ≤ budget n) (check : Checks p f) (label : ∀ x, f x ↔ g x = true) :
    Narrow (target n) g :=
  (squeeze p check).elim fun r hr =>
    finite_accuracy h (one_more h cost) r
      (Nat.le_trans (Nat.le_of_eq (congrArg (2*·) hr.1)) cost) hr.2 label

theorem arbitrary_width {S : Nat → Nat} (size : Poly S) :
    ∃ m, ∀ n, m ≤ n → ∀ q, ∀ p : Program (Fin (n+q)), p.size ≤ turns n*S n →
      ∀ (f : Word n → Prop) (g : Word n → Bool), Checks p f →
        (∀ x, f x ↔ g x = true) → Narrow (target n) g :=
  (accommodates ((Poly.constant 2).mul size)).elim fun m cap =>
    ⟨m, fun n ge _ p cost _ _ =>
      have paid : 2*p.size ≤ budget n :=
        Nat.le_trans (Nat.mul_le_mul_left 2 cost)
          (Nat.le_trans (Nat.le_of_eq (Vote.swap_left _ _ _)) (cap n ge).2)
      no_width_limit (cap n ge).1 p paid⟩

def negated (F : Family) : Family := fun n x => ¬F n x

theorem invert (b : Bool) : (¬b = true) ↔ (!b) = true :=
  match b with
  | true => ⟨fun diff => False.elim (diff rfl), fun h => nomatch h⟩
  | false => ⟨fun _ => rfl, fun _ h => nomatch h⟩

theorem no_matches (t : Word n → Bool) : agreement t (fun x => !t x) = 0 :=
  have ne : ∀ b : Bool, (if b then !b else !!b) = true → False := fun
    | true, h => nomatch h
    | false, h => nomatch h
  Cone.empty _ fun x _ => ne (t x)

theorem exact_outside (t : Word n → Bool) : ¬Narrow t t :=
  have le : turns n+1 ≤ rate n :=
    Nat.add_le_add_left (Nat.zero_lt_succ (height n)) (turns n)
  fun near => Nat.not_le_of_lt near.2 <| Nat.le_trans (Nat.mul_le_mul_right _ le)
    (Nat.le_of_eq (congrArg (rate n * ·) (diagonal t).symm))

theorem opposite_outside (t : Word n → Bool) : ¬Narrow t (fun x => !t x) :=
  fun near => Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq near.1 <|
    (congrArg (rate n * ·) (no_matches t)).trans (Nat.mul_zero _))

theorem local_transfer {t a b : Word n → Bool}
    (eq : ∀ x ∈ layer n, a x = b x) (h : Narrow t a) : Narrow t b :=
  have same : agreement t a = agreement t b :=
    agree_list fun x mem => congrArg (fun bit => if t x then bit else !bit) (eq x mem)
  have scaled := congrArg (rate n * ·) same
  ⟨Nat.lt_of_lt_of_eq h.1 scaled, Nat.lt_of_le_of_lt (Nat.le_of_eq scaled.symm) h.2⟩

theorem local_accuracy (h : Prepared n) (p : Program (Fin (n+q)))
    (cost : 2*p.size ≤ budget n)
    (label : ∀ x ∈ layer n, (∃ y : Word q, output p (append x y) = true) ↔ g x = true) :
    Narrow (target n) g :=
  let f : Word n → Prop := fun x => ∃ y : Word q, output p (append x y) = true
  have check : Checks p f := fun _ => Iff.rfl
  (squeeze p check).elim fun r hr =>
    (verified (one_more h cost) r hr.2
      (Nat.le_trans (Nat.le_of_eq (congrArg (2*·) hr.1)) cost)).elim fun a ha =>
        local_transfer (a := a) (fun x mem => bool_agree ((ha.2 x).symm.trans (label x mem)))
          (no_width_limit h p cost check ha.2)

theorem exact_lower (h : Prepared n) (p : Program (Fin (n+q)))
    (spec : ∀ x ∈ layer n, family n x ↔ ∃ y : Word q, output p (append x y) = true) :
    budget n < 2*p.size :=
  Nat.lt_of_not_ge fun cost =>
    exact_outside (target n) (local_accuracy h p cost (fun x mem => (spec x mem).symm))

theorem opposite_lower (h : Prepared n) (p : Program (Fin (n+q)))
    (spec : ∀ x ∈ layer n, (¬family n x) ↔ ∃ y : Word q, output p (append x y) = true) :
    budget n < 2*p.size :=
  Nat.lt_of_not_ge fun cost =>
    opposite_outside (target n) <| local_accuracy h p cost fun x mem =>
      (spec x mem).symm.trans (invert (target n x))

theorem both_excluded {S : Nat → Nat} (size : Poly S) :
    ∃ m, ∀ n, m ≤ n → ∀ q, ∀ p : Program (Fin (n+q)), p.size ≤ turns n*S n →
      (¬∀ x ∈ layer n, family n x ↔ ∃ y : Word q, output p (append x y) = true) ∧
      (¬∀ x ∈ layer n, (¬family n x) ↔ ∃ y : Word q, output p (append x y) = true) :=
  (accommodates ((Poly.constant 2).mul size)).elim fun m cap =>
    ⟨m, fun n ge _ p cost =>
      have paid : 2*p.size ≤ budget n :=
        Nat.le_trans (Nat.mul_le_mul_left 2 cost)
          (Nat.le_trans (Nat.le_of_eq (Vote.swap_left _ _ _)) (cap n ge).2)
      ⟨fun spec => Nat.not_le_of_lt (exact_lower (cap n ge).1 p spec) paid,
       fun spec => Nat.not_le_of_lt (opposite_lower (cap n ge).1 p spec) paid⟩⟩

theorem negated_correlates (T : Labelling) : Correlates T (negated (language T)) :=
  fun m => ⟨m, Nat.le_refl _, fun x => !T m x, fun x => invert (T m x), opposite_outside _⟩

theorem not_co_np : ¬InNP (negated family) :=
  fun h => no_correlation h (negated_correlates target)

end PNP.Pure.Hostile

#print axioms PNP.Pure.Hostile.one_more
#print axioms PNP.Pure.Hostile.no_width_limit
#print axioms PNP.Pure.Hostile.arbitrary_width
#print axioms PNP.Pure.Hostile.invert
#print axioms PNP.Pure.Hostile.no_matches
#print axioms PNP.Pure.Hostile.exact_outside
#print axioms PNP.Pure.Hostile.opposite_outside
#print axioms PNP.Pure.Hostile.local_transfer
#print axioms PNP.Pure.Hostile.local_accuracy
#print axioms PNP.Pure.Hostile.exact_lower
#print axioms PNP.Pure.Hostile.opposite_lower
#print axioms PNP.Pure.Hostile.both_excluded
#print axioms PNP.Pure.Hostile.negated_correlates
#print axioms PNP.Pure.Hostile.not_co_np
