import PNP.PureProduct
import PNP.PureCatalogue

/-!
# Exact comparison updates with arbitrary finite multiplicities

A single list of weighted pairs supplies both samples. Repetition gives
the same total length on each side and all changes use integer weights.
-/

namespace PNP.Pure.Vote

open Tape

variable {I X W : Type} {n : Nat}

def mass (w : I → Nat) : List I → Nat
  | [] => 0
  | i :: l => mass w l + w i

def copies (x : X) : Nat → List X
  | 0 => []
  | r+1 => x :: copies x r

def sample (w : I → Nat) (u : I → X) : List I → List X
  | [] => []
  | i :: l => copies (u i) (w i) ++ sample w u l

theorem unit (l : List I) : mass (fun _ => 1) l = l.length := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem component (w : I → Nat) {l : List I} {i : I} (mem : i ∈ l) :
    w i ≤ mass w l := by
  induction mem with
  | head => exact Nat.le_add_left _ _
  | tail _ _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem copies_size (x : X) (r : Nat) : (copies x r).length = r := by
  induction r with
  | zero => rfl
  | succ _ ih => exact congrArg Nat.succ ih

theorem sample_size (w : I → Nat) (u : I → X) (l : List I) :
    (sample w u l).length = mass w l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    exact (append_size _ _).trans ((add_eq (copies_size _ _) ih).trans (Nat.add_comm _ _))

theorem sample_forall {u : I → X} {P : X → Prop} {l : List I}
    (w : I → Nat) (h : ∀ i ∈ l, P (u i)) : ∀ x ∈ sample w u l, P x := by
  have keep : ∀ x r, P x → ∀ y ∈ copies x r, P y := by
    intro x r hx
    induction r with
    | zero => exact fun _ a => nomatch a
    | succ _ ih =>
      exact fun y a => by
        cases a with
        | head => exact hx
        | tail _ mem => exact ih y mem
  induction l with
  | nil => exact fun _ a => nomatch a
  | cons i l ih =>
    intro x hx
    exact (Catalogue.split_mem hx).elim (keep _ _ (h i (.head _)) x)
      (ih (fun j mem => h j (.tail _ mem)) x)

theorem repeated (x : Input W) (A : Batch W) (g : Input W → Bool) (r : Nat) :
    hits (copies x r ++ A) g = hits A g + bit (g x)*r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    exact (add_eq ih rfl).trans (Nat.add_assoc _ _ _)

theorem scale_eq (p : Nat) (u v : Bool) :
    scale p u v + bit u = (p+1) + bit v := by
  cases u <;> cases v <;> rfl

theorem change (p w : Nat) (u v : Bool) :
    w * scale p u v + bit u*w = (p+1)*w + bit v*w :=
  (add_eq rfl (Nat.mul_comm _ _)).trans <|
    (Nat.mul_add w _ _).symm.trans <|
    (times rfl (scale_eq p u v)).trans <|
    (Nat.mul_add _ _ _).trans (add_eq (Nat.mul_comm _ _) (Nat.mul_comm _ _))

theorem sum_grid (a b c d : Nat) : (a+b)+(c+d) = (a+c)+(b+d) :=
  (Nat.add_assoc _ _ _).symm.trans <|
    (add_eq (Nat.add_right_comm _ _ _) rfl).trans (Nat.add_assoc _ _ _)

def adjust (p : Nat) (w : I → Nat) (x y : I → Word n) (g : Word n → Bool) (i : I) :=
  w i * scale p (g (x i)) (g (y i))

theorem balance (p : Nat) (w : I → Nat) (x y : I → Word n) (g : Word n → Bool) (l : List I) :
    mass (adjust p w x y g) l + hits (sample w x l) g =
      (p+1)*mass w l + hits (sample w y l) g := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    exact (add_eq rfl (repeated (x i) (sample w x l) g (w i))).trans <|
      (sum_grid _ _ _ _).trans <|
      (add_eq ih (change p (w i) (g (x i)) (g (y i)))).trans <|
      (sum_grid _ _ _ _).trans <|
      add_eq (Nat.mul_add _ _ _).symm (repeated _ _ _ _).symm

def Edge (p : Nat) (B C : Batch (Fin n)) (g : Word n → Bool) :=
  B.length + (p+1) * hits C g ≤ (p+1) * hits B g

theorem decrease {p : Nat} {w : I → Nat} {x y : I → Word n} {g : Word n → Bool}
    {l : List I} (h : Edge p (sample w x l) (sample w y l) g) :
    (p+1)*mass (adjust p w x y g) l ≤ factor p * mass w l :=
  let a := hits (sample w x l) g
  let b := hits (sample w y l) g
  let r := p+1
  have eq : r*mass (adjust p w x y g) l + r*a =
      factor p * mass w l + ((sample w x l).length + r*b) :=
    (Nat.mul_add r _ _).symm.trans <|
      (times rfl (balance p w x y g l)).trans <|
      (Nat.mul_add _ _ _).trans <|
      (add_eq ((reassociate _ _ _).symm.trans <|
        (times (square p) rfl).trans (Nat.succ_mul _ _)) rfl).trans <|
      (Nat.add_assoc _ _ _).trans (add_eq rfl (add_eq (sample_size w x l).symm rfl))
  cancel_le <| Nat.le_trans (Nat.le_of_eq (Nat.add_comm _ _)) <|
    Nat.le_trans (Nat.le_of_eq eq) <|
    Nat.le_trans (Nat.add_le_add_left h _) (Nat.le_of_eq (Nat.add_comm _ _))

theorem scale_pos {p : Nat} (hp : 0 < p) (u v : Bool) : 0 < scale p u v := by
  cases u <;> cases v
  · exact Nat.zero_lt_succ _
  · exact Nat.zero_lt_succ _
  · exact hp
  · exact Nat.zero_lt_succ _

theorem adjust_pos {p : Nat} (hp : 0 < p) {w : I → Nat} (h : ∀ i, 0 < w i)
    (x y : I → Word n) (g : Word n → Bool) (i : I) : 0 < adjust p w x y g i :=
  Nat.mul_pos (h i) (scale_pos hp _ _)

theorem next_bound {r a t W V L : Nat} (h : r^t*W ≤ a^t*L) (dec : r*V ≤ a*W) :
    r^(t+1)*V ≤ a^(t+1)*L :=
  Nat.le_trans (Nat.le_of_eq (reassociate _ _ _)) <|
    Nat.le_trans (Nat.mul_le_mul_left _ dec) <|
    Nat.le_trans (Nat.le_of_eq (swap_left _ _ _)) <|
    Nat.le_trans (Nat.mul_le_mul_left _ h) <|
    Nat.le_of_eq ((swap_left _ _ _).trans (reassociate _ _ _).symm)

end PNP.Pure.Vote

#print axioms PNP.Pure.Vote.sample_size
#print axioms PNP.Pure.Vote.sample_forall
#print axioms PNP.Pure.Vote.balance
#print axioms PNP.Pure.Vote.decrease
#print axioms PNP.Pure.Vote.next_bound
