import PNP.PureFamily

/-!
# All-length bounds by a power of two with a linear exponent

The bound includes length zero. Closure under sums and products gives
closure under evaluation of any natural-coefficient polynomial.
-/

namespace PNP.Pure.Tape.TraceBound

def ExpBound (t : Nat → Nat) : Prop :=
  ∃ c d : Nat, ∀ n, t n ≤ 2^(c*n+d)

variable {p q : Nat → Nat}

theorem ExpBound.merge (a b c d n : Nat) :
    a*n+b+(c*n+d) = (a+c)*n+(b+d) := by
  rw [Nat.add_assoc (a*n),Nat.add_left_comm b,← Nat.add_assoc (a*n),
    Nat.mul_comm (a+c) n,Nat.mul_add,Nat.mul_comm n a,Nat.mul_comm n c]

theorem ExpBound.constant (k : Nat) : ExpBound (fun _ => k) :=
  ⟨0,k,fun _ => Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) (Nat.le_add_left _ _))⟩

theorem ExpBound.input : ExpBound (fun n => n) :=
  ⟨1,0,fun n => Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) (Nat.le_of_eq (Nat.one_mul n).symm))⟩

theorem ExpBound.add (hp : ExpBound p) (hq : ExpBound q) :
    ExpBound (fun n => p n + q n) := by
  obtain ⟨a,b,left⟩ := hp
  obtain ⟨c,d,right⟩ := hq
  refine ⟨a+c,b+d+1,?_⟩
  intro n
  have la := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (merge a b c d n))
  have lb := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq (merge a b c d n))
  have l := Nat.le_trans (left n) (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) la)
  have r := Nat.le_trans (right n) (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) lb)
  exact Nat.le_trans (Nat.add_le_add l r) (Nat.le_of_eq (Nat.mul_two _).symm)

theorem ExpBound.mul (hp : ExpBound p) (hq : ExpBound q) :
    ExpBound (fun n => p n * q n) := by
  obtain ⟨a,b,left⟩ := hp
  obtain ⟨c,d,right⟩ := hq
  refine ⟨a+c,b+d,?_⟩
  intro n
  exact Nat.le_trans (Nat.mul_le_mul (left n) (right n))
    (Nat.le_of_eq ((powers _ _ _).trans (congrArg (fun k => 2^k) (merge a b c d n))))

theorem ExpBound.compose (hp : ExpBound p) (poly : Poly q) :
    ExpBound (fun n => q (p n)) := by
  induction poly with
  | constant k => exact constant k
  | variableN => exact hp
  | add _ _ left right => exact left.add right
  | mul _ _ left right => exact left.mul right

theorem ExpBound.of_poly (poly : Poly p) : ExpBound p := input.compose poly

end PNP.Pure.Tape.TraceBound

#print axioms PNP.Pure.Tape.TraceBound.ExpBound.merge
#print axioms PNP.Pure.Tape.TraceBound.ExpBound.constant
#print axioms PNP.Pure.Tape.TraceBound.ExpBound.input
#print axioms PNP.Pure.Tape.TraceBound.ExpBound.add
#print axioms PNP.Pure.Tape.TraceBound.ExpBound.mul
#print axioms PNP.Pure.Tape.TraceBound.ExpBound.compose
#print axioms PNP.Pure.Tape.TraceBound.ExpBound.of_poly
