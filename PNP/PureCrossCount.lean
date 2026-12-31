import PNP.PureCrossCountShort

/-!
# One word with long crossing sequences at every selected cut

At each cut, equal sequences must imply pointwise equality of the
input words. The number of words with a short sequence at some cut
is bounded by the sum of the counts at the individual cuts.
-/

namespace PNP.Pure.Tape.CrossCount

variable {Q : Type} {k J C L : Nat}

theorem short_at_some (states : List Q) (cap : states.length ≤ C)
    (cover : ∀ q : Q, q ∈ states) (T : Word k → Nat → List Q)
    (inj : ∀ j, j < J → ∀ x y, T x j = T y j → Same x y) (L : Nat) :
    Exceptions (fun x => ∀ j, j < J → L ≤ (T x j).length) (J * capacity C L) :=
  uniform (fun j x => L ≤ (T x j).length) _ _ fun j hj =>
    short_exceptions states cap cover (fun x => T x j) (inj j hj) L

theorem many_long (states : List Q) (cap : states.length ≤ C)
    (cover : ∀ q : Q, q ∈ states) (T : Word k → Nat → List Q)
    (inj : ∀ j, j < J → ∀ x y, T x j = T y j → Same x y) (L : Nat) :
    ∃ good : List (Word k), Distinct good ∧
      (∀ x ∈ good, x ∈ words k ∧ ∀ j, j < J → L ≤ (T x j).length) ∧
      2^k ≤ good.length + J * capacity C L :=
  many (short_at_some states cap cover T inj L)

theorem all_long_sum (states : List Q) (cap : states.length ≤ C)
    (cover : ∀ q : Q, q ∈ states) (T : Word k → Nat → List Q)
    (inj : ∀ j, j < J → ∀ x y, T x j = T y j → Same x y)
    (gap : J * capacity C L < 2^k) :
    ∃ x ∈ words k, ∀ j, j < J → L ≤ (T x j).length :=
  exists_word (short_at_some states cap cover T inj L) gap

theorem all_long_strict (states : List Q) (cap : states.length ≤ C)
    (cover : ∀ q : Q, q ∈ states) (T : Word k → Nat → List Q)
    (inj : ∀ j, j < J → ∀ x y, T x j = T y j → Same x y)
    (gap : J * (C+1)^L < 2^k) :
    ∃ x : Word k, ∀ j, j < J → L < (T x j).length :=
  (all_long_sum states cap cover T inj
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left J (capacity_next C L)) gap)).elim
      fun x hx => ⟨x,hx.2⟩

theorem all_long (states : List Q) (cap : states.length ≤ C)
    (cover : ∀ q : Q, q ∈ states) (T : Word k → Nat → List Q)
    (inj : ∀ j, j < J → ∀ x y, T x j = T y j → Same x y)
    (gap : J * (C+1)^L < 2^k) :
    ∃ x : Word k, ∀ j, j < J → L ≤ (T x j).length :=
  (all_long_strict states cap cover T inj gap).elim fun x hx =>
    ⟨x,fun j hj => Nat.le_of_lt (hx j hj)⟩

theorem all_long_power (states : List Q) (cap : states.length ≤ C)
    (cover : ∀ q : Q, q ∈ states) (T : Word k → Nat → List Q)
    (inj : ∀ j, j < J → ∀ x y, T x j = T y j → Same x y)
    (two : 2 ≤ C) (gap : J * C^L ≤ 2^k) :
    ∃ x : Word k, ∀ j, j < J → L ≤ (T x j).length :=
  (Nat.eq_zero_or_pos J).elim
    (fun zero => ⟨fun _ => false,fun j hj =>
      False.elim (Nat.not_lt_zero j (Nat.lt_of_lt_of_eq hj zero))⟩)
    (fun pos =>
      have lt := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (capacity_strict two L) pos) gap
      (all_long_sum states cap cover T inj lt).elim fun x hx => ⟨x,hx.2⟩)

theorem two_long (states : List Q) (cap : states.length ≤ C)
    (cover : ∀ q : Q, q ∈ states) (T U : Word k → Nat → List Q)
    (injT : ∀ j, j < J → ∀ x y, T x j = T y j → Same x y)
    (injU : ∀ j, j < J → ∀ x y, U x j = U y j → Same x y)
    (gap : J * (C+1)^L + J * (C+1)^L < 2^k) :
    ∃ x : Word k, (∀ j, j < J → L ≤ (T x j).length) ∧
      (∀ j, j < J → L ≤ (U x j).length) :=
  have capJ := Nat.mul_le_mul_left J (capacity_power C L)
  (exists_word (both (short_at_some states cap cover T injT L)
      (short_at_some states cap cover U injU L))
    (Nat.lt_of_le_of_lt (Nat.add_le_add capJ capJ) gap)).elim fun x hx => ⟨x,hx.2⟩

theorem family_long {Q : Nat → Type} {I : Nat} (J C L : Nat → Nat)
    (states : ∀ i, List (Q i))
    (cap : ∀ i, i < I → (states i).length ≤ C i)
    (cover : ∀ i, i < I → ∀ q : Q i, q ∈ states i)
    (T : ∀ i, Word k → Nat → List (Q i))
    (inj : ∀ i, i < I → ∀ j, j < J i → ∀ x y, T i x j = T i y j → Same x y)
    (gap : costSum (fun i => J i * capacity (C i) (L i)) I < 2^k) :
    ∃ x : Word k, ∀ i, i < I → ∀ j, j < J i → L i ≤ (T i x j).length :=
  have ex := simultaneous
    (fun i x => ∀ j, j < J i → L i ≤ (T i x j).length)
    (fun i => J i * capacity (C i) (L i)) I fun i hi =>
      short_at_some _ (cap i hi) (cover i hi) (T i) (inj i hi) (L i)
  (exists_word ex gap).elim fun x hx => ⟨x,hx.2⟩

theorem uniform_long {Q : Nat → Type} {I : Nat} (states : ∀ i, List (Q i))
    (cap : ∀ i, i < I → (states i).length ≤ C)
    (cover : ∀ i, i < I → ∀ q : Q i, q ∈ states i)
    (T : ∀ i, Word k → Nat → List (Q i))
    (inj : ∀ i, i < I → ∀ j, j < J → ∀ x y, T i x j = T i y j → Same x y)
    (gap : I * (J * (C+1)^L) < 2^k) :
    ∃ x : Word k, ∀ i, i < I → ∀ j, j < J → L < (T i x j).length :=
  have ex := uniform (fun i x => ∀ j, j < J → L+1 ≤ (T i x j).length)
    (J * capacity C (L+1)) I fun i hi =>
      short_at_some _ (cap i hi) (cover i hi) (T i) (inj i hi) (L+1)
  have small := Nat.mul_le_mul_left I (Nat.mul_le_mul_left J (capacity_next C L))
  (exists_word ex (Nat.lt_of_le_of_lt small gap)).elim fun x hx => ⟨x,hx.2⟩

/- At equality in the geometric-sum bound, separate witnesses need not
give a common witness. This example concerns the abstract injectivity
hypothesis. It makes no assertion about realization by a machine. -/

def pairIndex (a b : Bool) : Nat :=
  if a then if b then 3 else 2 else if b then 1 else 0

theorem index_bound : ∀ a b, pairIndex a b < 4 := by decide

theorem index_injective :
    ∀ a b c d, pairIndex a b = pairIndex c d → a = c ∧ b = d := by decide

theorem boundary_example :
    4 * capacity 2 1 = 2^2 ∧ 1 * (2+1)^1 < 2^2 ∧
    ∃ T : Word 2 → Nat → List Bool,
      (∀ j, j < 4 → ∀ x y, T x j = T y j → Same x y) ∧
      (∀ j, j < 4 → ∃ x, 1 < (T x j).length) ∧
      ¬∃ x, ∀ j, j < 4 → 1 ≤ (T x j).length :=
  let u := fun x : Word 2 => x ⟨0,by decide⟩
  let v := fun x : Word 2 => x ⟨1,by decide⟩
  let index := fun x => pairIndex (u x) (v x)
  let T := fun x j => if index x = j then [] else [u x,v x]
  have agree : ∀ x y, u x = u y ∧ v x = v y → Same x y :=
    fun _ _ pair => fun
      | ⟨0,_⟩ => pair.1
      | ⟨1,_⟩ => pair.2
      | ⟨i+2,lt⟩ => False.elim (Nat.not_lt_of_ge (Nat.le_add_left 2 i) lt)
  have inj : ∀ j x y, T x j = T y j → Same x y :=
    fun j x y eq =>
      if hx : index x = j then
        if hy : index y = j then
          agree x y (index_injective _ _ _ _ (hx.trans hy.symm))
        else
          have bad : [] = [u y,v y] :=
            (ite_eq_left hx).symm.trans (eq.trans (ite_eq_right hy))
          nomatch bad
      else
        if hy : index y = j then
          have bad : [u x,v x] = [] :=
            (ite_eq_right hx).symm.trans (eq.trans (ite_eq_left hy))
          nomatch bad
        else
          have pair : [u x,v x] = [u y,v y] :=
            (ite_eq_right hx).symm.trans (eq.trans (ite_eq_right hy))
          agree x y ⟨(List.cons.inj pair).1,(List.cons.inj (List.cons.inj pair).2).1⟩
  have cover : ∀ q : Bool, q ∈ [false,true] := fun
    | false => .head _
    | true => .tail _ (.head _)
  have small : 1 * (2+1)^1 < 2^2 := Nat.lt_succ_self 3
  ⟨rfl,small,T,fun j _ => inj j,fun j _ =>
    (all_long_strict [false,true] (Nat.le_refl 2) cover (fun x _ => T x j)
      (fun _ _ => inj j) small).elim fun x hx => ⟨x,hx 0 (Nat.lt_succ_self 0)⟩,
    fun shared => shared.elim fun x hx =>
      have empty : T x (index x) = [] := ite_eq_left rfl
      Nat.not_succ_le_zero 0 <| Nat.le_trans (hx _ (index_bound _ _))
        (Nat.le_of_eq (congrArg List.length empty))⟩

end PNP.Pure.Tape.CrossCount

#print axioms PNP.Pure.Tape.CrossCount.short_at_some
#print axioms PNP.Pure.Tape.CrossCount.many_long
#print axioms PNP.Pure.Tape.CrossCount.all_long_sum
#print axioms PNP.Pure.Tape.CrossCount.all_long_strict
#print axioms PNP.Pure.Tape.CrossCount.all_long
#print axioms PNP.Pure.Tape.CrossCount.all_long_power
#print axioms PNP.Pure.Tape.CrossCount.two_long
#print axioms PNP.Pure.Tape.CrossCount.family_long
#print axioms PNP.Pure.Tape.CrossCount.uniform_long
#print axioms PNP.Pure.Tape.CrossCount.index_bound
#print axioms PNP.Pure.Tape.CrossCount.index_injective
#print axioms PNP.Pure.Tape.CrossCount.boundary_example
