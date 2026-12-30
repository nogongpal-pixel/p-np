import PNP.PureHostileFamily

/-!
# Agreement of the projected tests on the entire layer

All scores use the same largest Hamming layer and the same two-sided
strict inequalities as the original circuit result. Here the target is
an argument, so that the scope of each statement is explicit.
-/

namespace PNP.Pure.Hostile

open Tape Balance

variable {n : Nat} {t g : Word n → Bool} {f : Word n → Prop}

abbrev Labelling := (n : Nat) → Word n → Bool

def language (T : Labelling) : Family := fun n x => T n x = true

def point (t g : Word n → Bool) (x : Word n) :=
  if t x then g x else !(g x)

def agreement (t g : Word n → Bool) :=
  hits (layer n) (point t g)

def Narrow (t g : Word n → Bool) :=
  height n*(layer n).length < rate n*agreement t g ∧
  rate n*agreement t g < (turns n+1)*(layer n).length

theorem diagonal (t : Word n → Bool) : agreement t t = (layer n).length :=
  have self : ∀ b : Bool, (if b then b else !b) = true := fun
    | true => rfl
    | false => rfl
  Cone.full _ fun x _ => self (t x)

theorem complement (t g : Word n → Bool) :
    agreement t g + agreement t (fun x => !g x) = (layer n).length :=
  have flip : ∀ a b : Bool, (if a then !b else !!b) = !(if a then b else !b) := fun
    | true, _ => rfl
    | false, _ => rfl
  have eq : ∀ x, point t (fun y => !g y) x = !(point t g x) :=
    fun x => flip (t x) (g x)
  (add_eq rfl (Vote.hits_eq eq _)).trans (Cone.partition _ _)

theorem bounds (high : rate n*agreement t g < (turns n+1)*(layer n).length)
    (low : rate n*agreement t (fun x => !g x) < (turns n+1)*(layer n).length) :
    Narrow t g :=
  have sum : height n+(turns n+1) = rate n := (Nat.succ_add (height n) (turns n)).symm
  have eq : height n*(layer n).length + (turns n+1)*(layer n).length =
      rate n * agreement t g + rate n * agreement t (fun x => !g x) :=
    (add_eq (Nat.mul_comm _ _) (Nat.mul_comm _ _)).trans <|
      (Nat.mul_add _ _ _).symm.trans <| (Nat.mul_comm _ _).trans <|
        (Vote.times sum (complement t g).symm).trans (Nat.mul_add _ _ _)
  ⟨Nat.lt_of_add_lt_add_right <| Nat.lt_of_le_of_lt (Nat.le_of_eq eq)
    (Nat.add_lt_add_left low _), high⟩

theorem sample_score (g : Word n → Bool) :
    hits (yesSet n) (point (target n) g) + hits (noSet n) (point (target n) g) =
      correct (yesSet n) (noSet n) g :=
  have pos : hits (yesSet n) (point (target n) g) = hits (yesSet n) g :=
    agree_list (fun x mem => ite_eq_left ((marked n).1 x mem))
  have neg : hits (noSet n) (point (target n) g) = Cone.misses (noSet n) g :=
    agree_list (fun x mem => ite_eq_right ((marked n).2 x mem))
  add_eq pos neg

theorem swap_counts (g : Word n → Bool) :
    correct (yesSet n) (noSet n) (fun x => !g x) = correct (noSet n) (yesSet n) g :=
  have twice : Cone.misses (noSet n) (fun x => !g x) = hits (noSet n) g :=
    Vote.hits_eq (fun x => (involution (g x)).symm) _
  (add_eq rfl twice).trans (Nat.add_comm _ _)

theorem on_layer (h : Prepared n) (g : Word n → Bool)
    (low : rate n * correct (yesSet n) (noSet n) g < (rate n+1)*massAt n) :
    rate n * agreement (target n) g < (turns n+1)*(layer n).length :=
  (leftover h.2).elim fun r rest =>
    have cap : agreement (target n) g ≤ correct (yesSet n) (noSet n) g + r :=
      Nat.le_trans (outliers (rate n) (pool n) (point (target n) g) rest.1)
        (Nat.le_of_eq (add_eq (sample_score g) rfl))
    calc
      _ ≤ rate n * (correct (yesSet n) (noSet n) g + r) := Nat.mul_le_mul_left _ cap
      _ = rate n * correct (yesSet n) (noSet n) g + rate n*r := Nat.mul_add _ _ _
      _ < (rate n+1)*massAt n + massAt n := Nat.add_lt_add low rest.2
      _ = (turns n+1)*(massAt n + massAt n) := half_factor n
      _ ≤ _ := Nat.mul_le_mul_left _ <| Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq rest.1.symm)

theorem pair_accuracy (h : Prepared n) (listed : Listed n (budget n) (budget n) f)
    (label : ∀ x, f x ↔ g x = true) :
    rate n * correct (yesSet n) (noSet n) g < (rate n+1)*massAt n ∧
    rate n * correct (noSet n) (yesSet n) g < (rate n+1)*massAt n :=
  have both := closeness h
  have len := sizes h
  ⟨predict_limit (transport both.1 listed label) len.2 (slack_bound n),
   predict_limit (transport both.2 listed label) len.1 (slack_bound n)⟩

theorem listed_accuracy (h : Prepared n) (listed : Listed n (budget n) (budget n) f)
    (label : ∀ x, f x ↔ g x = true) : Narrow (target n) g :=
  have pair := pair_accuracy h listed label
  bounds (on_layer h g pair.1) <| on_layer h _ <| Nat.lt_of_le_of_lt
    (Nat.le_of_eq (congrArg (rate n * ·) (swap_counts g))) pair.2

theorem finite_accuracy (h : Prepared n) {q : Nat} (width : q ≤ budget n)
    (p : Program (Fin (n+q))) (cost : 2*p.size ≤ budget n) (check : Checks p f)
    (label : ∀ x, f x ↔ g x = true) : Narrow (target n) g :=
  listed_accuracy h (verified width p check cost) label

theorem projected {Q S : Nat → Nat} (len : Poly Q) (size : Poly S) :
    ∃ m, ∀ n, m ≤ n → ∀ q, q ≤ turns n*Q n →
      ∀ p : Program (Fin (n+q)), p.size ≤ turns n*S n →
        ∀ (f : Word n → Prop) (g : Word n → Bool), Checks p f →
          (∀ x, f x ↔ g x = true) → Narrow (target n) g :=
  (covers_big len size).elim fun m cover =>
    ⟨m, fun n ge q width p cost f _ checks label =>
      listed_accuracy (cover n ge).1 ((cover n ge).2 q width p cost f checks) label⟩

theorem np_accuracy {F : Family} (h : InNP F) :
    ∃ m, ∀ n, m ≤ n → ∀ g : Word n → Bool,
      (∀ x, F n x ↔ g x = true) → Narrow (target n) g :=
  (covers_np h).elim fun m cover =>
    ⟨m, fun n ge _ => listed_accuracy (cover n ge).1 (cover n ge).2⟩

end PNP.Pure.Hostile

#print axioms PNP.Pure.Hostile.diagonal
#print axioms PNP.Pure.Hostile.complement
#print axioms PNP.Pure.Hostile.bounds
#print axioms PNP.Pure.Hostile.sample_score
#print axioms PNP.Pure.Hostile.swap_counts
#print axioms PNP.Pure.Hostile.on_layer
#print axioms PNP.Pure.Hostile.pair_accuracy
#print axioms PNP.Pure.Hostile.listed_accuracy
#print axioms PNP.Pure.Hostile.finite_accuracy
#print axioms PNP.Pure.Hostile.projected
#print axioms PNP.Pure.Hostile.np_accuracy
