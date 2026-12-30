import PNP.PureBalanceAdvantage

/-!
# Exponential accuracy threshold without a uniqueness hypothesis

A single block can contain every certificate. Its deterministic union
costs at most (v+1) times the number of certificates for a verifier
with at most v gates. The union needs to agree with the predictor
only on the selected layer. Both signs of correlation are covered.
-/

namespace PNP.Pure.Balance

open Tape Vote

variable {n m v : Nat} {p : Program (Fin (n+m))} {g : Word n → Bool}

def ProjectsOnLayer (p : Program (Fin (n+m))) (g : Word n → Bool) :=
  ∀ x ∈ layer n, (∃ y : Word m, output p (append x y) = true) ↔ g x = true

def OutsideBand (g : Word n → Bool) :=
  ¬(height n * (layer n).length < rate n * scoreOn g ∧
    rate n * scoreOn g < (turns n+1) * (layer n).length)

theorem projected_union (p : Program (Fin (n+m))) :
    ∃ r : Program (Fin n), r.size ≤ (p.size+1)*2^m ∧
      ∀ x : Word n, (∃ y : Word m, output p (append x y) = true) ↔ output r x = true :=
  (unite p (slice_solves p) (words m)).elim fun r h =>
    ⟨r, Nat.le_trans h.1 (Nat.le_of_eq (times rfl (word_count _))), fun x =>
      Iff.trans
        ⟨fun yes => yes.elim fun y hit => (representatives y).elim fun z hz =>
          have same := program_respects p (same_append (x := x) (x' := x) (fun _ => rfl) hz.2)
          ⟨z,hz.1,(slice_solves p _).mpr (same.trans hit)⟩,
         fun yes => yes.elim fun y hit => ⟨y,(slice_solves p _).mp hit.2⟩⟩ (h.2 x)⟩

/-- At the two-sided threshold, one block suffices and witnesses may overlap. -/
theorem unrestricted_volume (cost : p.size ≤ v) (mark : ProjectsOnLayer p g)
    (good : Enough n (rate n+rate n) (turns n)) (win : OutsideBand g) :
    turns n * turns n < 2^m * charge n v :=
  Nat.lt_of_not_ge fun cap =>
    (projected_union p).elim fun r hr =>
      have room := room_block (Nat.pow_pos (Nat.zero_lt_succ 1)) cap
      have cheap := Nat.le_trans hr.1 (Nat.mul_le_mul_right _ (Nat.succ_le_succ cost))
      have near := two_sided (extend_both good (hard_sample room r cheap))
      have eq : scoreOn (output r) = scoreOn g :=
        agree_list fun x mem => congrArg (fun b => if target n x then b else !b)
          (bool_agree ((hr.2 x).symm.trans (mark x mem)))
      have scale := congrArg (rate n * ·) eq
      win ⟨Nat.lt_of_lt_of_eq near.1 scale, Nat.lt_of_le_of_lt (Nat.le_of_eq scale.symm) near.2⟩

theorem square_penalty {d j D : Nat} (cost : D ≤ n^d) (scale : n ≤ 2^j)
    (high : turns n * turns n < 2^m * D) : quarter n * 2 < m + j*d :=
  have eq : 2^(quarter n * 2) = turns n * turns n :=
    (congrArg (2^·) (Nat.mul_two _)).trans <|
      (powers _ _ _).symm.trans (times (turns_eq n).symm (turns_eq n).symm)
  have upper : D ≤ 2^(j*d) :=
    Nat.le_trans cost <| Nat.le_trans (Nat.pow_le_pow_left scale _) (Nat.le_of_eq (power_power _ _ _))
  have gap : 2^(quarter n * 2) < 2^(m + j*d) :=
    Nat.lt_of_le_of_lt (Nat.le_of_eq eq) <| Nat.lt_of_lt_of_le high <|
      Nat.le_trans (Nat.mul_le_mul_left _ upper) (Nat.le_of_eq (powers _ _ _))
  Nat.lt_of_not_ge fun le => Nat.not_le_of_lt gap (Nat.pow_le_pow_right (Nat.zero_lt_succ _) le)

/-- Uniform in the width, verifier and predictor after fixing the size polynomial.
Choose the least j with n ≤ 2^j to lose only logarithmically many bits. -/
theorem unrestricted_bits {P : Nat → Nat} (poly : Poly P) :
    ∃ d a : Nat, ∀ n, a ≤ n → ∀ m, ∀ p : Program (Fin (n+m)),
      p.size ≤ P (n+m) → ∀ g : Word n → Bool,
        ProjectsOnLayer p g → OutsideBand g →
          ∀ j : Nat, n ≤ 2^j → quarter n * 2 < m + j*d :=
  room_eventually.elim fun a room =>
    (charge_polynomial poly Poly.variableN).eventual.elim fun d hd => hd.elim fun b cost =>
      ⟨d,a+b,fun n ge m _ size _ mark win _ scale =>
        (Nat.lt_or_ge n m).elim
          (fun big =>
            have le : quarter n * 2 ≤ n := Nat.le_trans
              (Nat.mul_le_mul_left _ (by decide : 2 ≤ 4)) (bracket n).1
            Nat.lt_of_le_of_lt le (Nat.lt_of_lt_of_le big (Nat.le_add_right _ _)))
          (fun short =>
            have gate := Nat.le_trans size (lengths_increase poly (Nat.add_le_add_left short n))
            square_penalty (cost n (Nat.le_trans (Nat.le_add_left _ _) ge)) scale
              (unrestricted_volume gate mark (room n (Nat.le_trans (Nat.le_add_right _ _) ge)) win))⟩

theorem marks_project {V : Family} (sol : Solves p (V (n+m))) (mark : Marks V m g) :
    ProjectsOnLayer p g :=
  fun x _ => Iff.trans
    ⟨fun yes => yes.elim fun y hit => ⟨y,(sol _).mpr hit⟩,
     fun yes => yes.elim fun y hit => ⟨y,(sol _).mp hit⟩⟩ (mark x)

/-!
## A sharp limitation of adding block gaps

Split each of the two actual marked samples into halves. The two
one-bit certificates accept complementary halves on positives and
the same half on negatives. There is no gate cost bound in this
counterexample to the addition step.
-/

namespace Collision

variable {A : Batch (Fin n)} {i t : Nat} {a b : Word n → Bool}

theorem concat_hits (f : Word n → Bool) (L R : Batch (Fin n)) :
    hits (L ++ R) f = hits L f + hits R f :=
  match L with
  | [] => (Nat.zero_add _).symm
  | x::xs => (add_eq (concat_hits f xs R) (Eq.refl (bit (f x)))).trans (Nat.add_right_comm _ _ _)

theorem half_sample (u : Unique A) (onTop : Cycle.On i A) (len : A.length = t+t) :
    ∃ L : Batch (Fin n), hits A (Cone.positive L) = t :=
  (split_batch t A (Nat.le_of_eq len)).elim fun L info => info.elim fun R parts =>
    have total : t+t = L.length + R.length :=
      len.symm.trans ((congrArg List.length parts.1).trans (append_size L R))
    have low : t ≤ L.length :=
      Nat.le_of_not_lt fun lt => Nat.not_le_of_lt (Nat.add_lt_add_right lt t) <|
        Nat.le_trans (Nat.le_of_eq total)
          (Nat.add_le_add_left parts.2.2 _)
    have eq := Nat.le_antisymm parts.2.1 low
    have du : Unique (L ++ R) := parts.1 ▸ u
    have sep := (disassemble du).2.2
    have top : Cycle.On i (L ++ R) := parts.1 ▸ onTop
    have no : hits R (Cone.positive L) = 0 :=
      Cone.empty _ fun y hy yes => ((Cone.positive_iff L y).mp yes).elim fun x hx =>
        sep x hx.1 y hy (aligned (top x (List.mem_append_left _ hx.1))
          (top y (List.mem_append_right _ hy)) hx.2)
    have full : hits L (Cone.positive L) = t := (Cone.full _ (up_yes L)).trans eq
    ⟨L, (congrArg (fun X => hits X (Cone.positive L)) parts.1).trans <|
      (concat_hits _ _ _).trans (add_eq full no)⟩

def Stable (a : Word n → Bool) :=
  ∀ x y, Same x y → a x = a y

theorem cone_stable (L : Batch (Fin n)) : Stable (Cone.positive L) :=
  fun _ _ eq => bool_agree ⟨(mono_up L) _ _ (Cycle.sub_of_same eq),
    (mono_up L) _ _ (Cycle.sub_of_same fun i => (eq i).symm)⟩

def mix (a b : Word n → Bool) (x : Word n) :=
  if target n x then a x else b x

theorem mix_stable (ha : Stable a) (hb : Stable b) : Stable (mix a b) :=
  fun x y eq =>
    have f := congrArg (fun (z : Bool) (u v : Bool) => if z then u else v)
      (cone_stable (positive n) x y eq)
    have k := congr f (ha x y eq)
    have l := congr k (hb x y eq)
    l

theorem mix_left (a b : Word n → Bool) (x : Word n) (mem : x ∈ positive n) :
    mix a b x = a x :=
  ite_eq_left ((target_iff x).mp ((labels _ _ _).1 x mem))

theorem mix_right (a b : Word n → Bool) (x : Word n) (mem : x ∈ negative n) :
    mix a b x = b x :=
  ite_eq_right fun hit => (labels _ _ _).2 x mem ((target_iff x).mpr hit)

def flip (a : Word n → Bool) := fun x => !(a x)

theorem half_flip (len : (positive n).length = t+t) (half : hits (positive n) a = t) :
    hits (positive n) (flip a) = t :=
  have eq : t + hits (positive n) (flip a) = t+t :=
    (add_eq half.symm rfl).trans ((Cone.partition _ a).trans len)
  Nat.le_antisymm
    (Nat.le_of_not_lt fun lt => Nat.ne_of_lt (Nat.add_lt_add_left lt _) eq.symm)
    (Nat.le_of_not_lt fun lt => Nat.ne_of_lt (Nat.add_lt_add_left lt _) eq)

theorem one_gap (pos : 0 < massAt n)
    (ha : hits (positive n) a = t) (hb : hits (negative n) b = t) :
    Gap (positive n) (negative n) (mix a b) 1 :=
  have eq : hits (positive n) (mix a b) = hits (negative n) (mix a b) :=
    ((agree_list (mix_left a b)).trans ha).trans ((agree_list (mix_right a b)).trans hb).symm
  Nat.lt_of_le_of_lt (Nat.le_of_eq (times rfl eq))
    (Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.zero_lt_succ _) pos))

theorem both_fail (a : Word n → Bool) (width : 4 ≤ rate n)
    (len : (positive n).length = massAt n) (twice : massAt n = t+t)
    (hb : hits (negative n) b = t) :
    ¬Gap (positive n) (negative n) (fun x => mix a b x || mix (flip a) b x) 2 :=
  let f := fun x => mix a b x || mix (flip a) b x
  have on : hits (positive n) f = t+t :=
    have taut : ∀ z : Bool, (z || !z) = true := fun | true | false => rfl
    (Cone.full _ fun x mem => (congr (congrArg Bool.or (mix_left a b x mem))
      (mix_left (flip a) b x mem)).trans (taut (a x))).trans (len.trans twice)
  have off : hits (negative n) f = t :=
    (agree_list fun x mem => (congr (congrArg Bool.or (mix_right a b x mem))
      (mix_right (flip a) b x mem)).trans (Bool.or_self (b x))).trans hb
  have limit : 2 * massAt n ≤ rate n * t :=
    Nat.le_trans (Nat.le_of_eq ((times rfl (twice.trans (Nat.two_mul _).symm)).trans
      (reassociate 2 2 t).symm)) (Nat.mul_le_mul_right _ width)
  Nat.not_lt_of_ge <| Nat.le_trans (Nat.add_le_add (Nat.le_of_eq (times rfl off)) limit)
    (Nat.le_of_eq ((Nat.mul_add _ _ _).symm.trans (times rfl on.symm)))

def selectedBit (a b : Word n → Bool) (z : Word (n+1)) :=
  (if z (last n) then b else a) (initWord z)

def selector (a b : Word n → Bool) : Family :=
  fun k w => ∃ eq : k = n+1, selectedBit a b (eq ▸ w) = true

def cert (y : Bool) : Word 1 := fun _ => y

theorem selector_spec (ha : Stable a) (hb : Stable b) (x : Word n) (y : Word 1) :
    selector a b (n+1) (append x y) ↔ (if y (last 0) = true then b else a) x = true :=
  let z := append x y
  have left : Same (initWord z) x := fun i => append_left x y i
  have right : z (last n) = y (last 0) := snoc_end x _
  have stable : Stable (if y (last 0) = true then b else a) :=
    (if h : y (last 0) = true then (ite_eq_left h).symm ▸ hb else (ite_eq_right h).symm ▸ ha)
  have step := congrArg (fun e : Bool => (if e then b else a) (initWord z)) right
  have eq : (if z (last n) = true then b else a) (initWord z) = (if y (last 0) = true then b else a) x :=
    step.trans (stable _ _ left)
  ⟨fun yes => yes.elim fun _ hit => eq.symm.trans hit, fun hit => ⟨rfl,eq.trans hit⟩⟩

theorem in_one {x y : Word 1} : x ∈ [y] → x = y
  | .head _ => rfl
  | .tail _ mem => nomatch mem

theorem recognize_bit (ha : Stable a) (hb : Stable b) (y : Bool) :
    Recognizes (selector a b) [cert y] (if y then b else a) :=
  fun x =>
    have unit : accepts (selector a b) [cert y] x ↔ selector a b (n+1) (append x (cert y)) :=
      ⟨fun h => h.elim fun _ p => (in_one p.1) ▸ p.2,
       fun h => ⟨_,.head _,h⟩⟩
    unit.trans (selector_spec ha hb x (cert y))

theorem recognize_pair (ha : Stable a) (hb : Stable b) :
    Recognizes (selector a b) ([cert false] ++ [cert true]) (fun x => a x || b x) :=
  have l : Recognizes (selector a b) [cert false] a := recognize_bit ha hb false
  have r : Recognizes (selector a b) [cert true] b := recognize_bit ha hb true
  fun x => ⟨accept_append (fun z => (l z).mp) (fun z => (r z).mp) x,
    fun h => ((or_bit _ _).mpr h).elim
      (fun hit => ((l x).mpr hit).elim fun y hy => ⟨y,List.mem_append_left _ hy.1,hy.2⟩)
      (fun hit => ((r x).mpr hit).elim fun y hy => ⟨y,List.mem_append_right _ hy.1,hy.2⟩)⟩

theorem certs_apart : Avoids [cert false] [cert true] :=
  fun x hx y hy eq =>
    have left : x (last 0) = false := congrArg (fun z => z (last 0)) (in_one hx)
    have right : y (last 0) = true := congrArg (fun z => z (last 0)) (in_one hy)
    have bad : false = true := left.symm.trans ((eq _).trans right)
    nomatch bad

theorem one_bit {y z : Word 1} (eq : y (last 0) = z (last 0)) : Same y z :=
  fun i =>
    have h : i = last 0 := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.zero_le _))
    (congrArg y h).trans (eq.trans (congrArg z h).symm)

theorem exclusive (ha : Stable a) (hb : Stable b)
    (only : ∀ x ∈ A, a x = true → b x = true → False) : SingleOn (selector a b) A 1 :=
  fun x mem y z first second =>
    have split : ∀ u v : Bool, (if u then b else a) x = true →
        (if v then b else a) x = true → u = v := fun
      | false, false, _, _ => rfl
      | false, true, l, r => False.elim (only x mem l r)
      | true, false, r, l => False.elim (only x mem l r)
      | true, true, _, _ => rfl
    one_bit (split _ _ ((selector_spec ha hb x y).mp first) ((selector_spec ha hb x z).mp second))

theorem single_left (ha : Stable a) (hb : Stable b) :
    SingleOn (selector (mix a b) (mix (flip a) b)) (positive n) 1 :=
  have stable : Stable (flip a) := fun x y h => congrArg Bool.not (ha x y h)
  exclusive (mix_stable ha hb) (mix_stable stable hb) fun x mem l r =>
    have yes : a x = true := (mix_left a b x mem).symm.trans l
    have no : !(a x) = true := (mix_left (flip a) b x mem).symm.trans r
    have bad : false = true := (congrArg Bool.not yes).symm.trans no
    nomatch bad

def Failure (n : Nat) :=
  ∃ (V : Family) (a b : Word n → Bool),
    Avoids [cert false] [cert true] ∧
    SingleOn V (positive n) 1 ∧ ¬SingleOn V (negative n) 1 ∧
    Recognizes V [cert false] a ∧ Recognizes V [cert true] b ∧
    Recognizes V ([cert false] ++ [cert true]) (fun x => a x || b x) ∧
    Gap (positive n) (negative n) a 1 ∧ Gap (positive n) (negative n) b 1 ∧
    ¬Gap (positive n) (negative n) (fun x => a x || b x) 2

theorem witness (ha : Stable a) (hb : Stable b) (width : 4 ≤ rate n)
    (len : (positive n).length = massAt n) (twice : massAt n = t+t)
    (left : hits (positive n) a = t) (right : hits (negative n) b = t) : Failure n :=
  let g := mix a b
  let h := mix (flip a) b
  let V := selector g h
  have pos : 0 < massAt n :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) (margin n (budget n) (Nat.zero_lt_succ (height n)))
  have first := one_gap pos left right
  have second := one_gap pos (half_flip (len.trans twice) left) right
  have failed := both_fail a width len twice right
  have sg := mix_stable ha hb
  have sh : Stable h := mix_stable (fun x y eq => congrArg Bool.not (ha x y eq)) hb
  have l : Recognizes V [cert false] g := recognize_bit sg sh false
  have r : Recognizes V [cert true] h := recognize_bit sg sh true
  have both := recognize_pair sg sh
  ⟨V,g,h,certs_apart,single_left ha hb,
   fun unique => failed (gap_join unique certs_apart l r both first second),
   l,r,both,first,second,failed⟩

/-- Actual marked samples at a feasible length, with two distinct one-bit certificates. -/
theorem gap_counterexample (ready : Enough n 0 (turns n)) (width : 4 ≤ rate n) :
    Failure n :=
  let t := turns n * tolerance (rate n) (Catalogue.ceiling n (budget n))
  have twice : massAt n = t+t := product_sum (turns n) (turns n) _
  have pair := clean n (budget n) (turns n)
  have incl := included n (budget n) (turns n)
  have len := counts (optimal ready).2
  (half_sample pair.leftOnce incl.1 (len.1.trans twice)).elim fun L hl =>
    (half_sample pair.rightOnce incl.2 (len.2.trans twice)).elim fun R hr =>
      witness (cone_stable L) (cone_stable R) width len.1 twice hl hr

theorem eventual_failure : ∃ a, ∀ n, a ≤ n → Failure n :=
  (feasible (Poly.constant 0)).elim fun a fit =>
    (grows_past (Poly.constant 2)).elim fun b high =>
      ⟨a+b,fun n ge =>
        have k := high n (Nat.le_trans (Nat.le_add_left _ _) ge)
        gap_counterexample (fit n (Nat.le_trans (Nat.le_add_right _ _) ge)) (Nat.add_le_add k k)⟩

end Collision
end PNP.Pure.Balance

#print axioms PNP.Pure.Balance.projected_union
#print axioms PNP.Pure.Balance.unrestricted_volume
#print axioms PNP.Pure.Balance.square_penalty
#print axioms PNP.Pure.Balance.unrestricted_bits
#print axioms PNP.Pure.Balance.marks_project
#print axioms PNP.Pure.Balance.Collision.concat_hits
#print axioms PNP.Pure.Balance.Collision.half_sample
#print axioms PNP.Pure.Balance.Collision.cone_stable
#print axioms PNP.Pure.Balance.Collision.mix_stable
#print axioms PNP.Pure.Balance.Collision.mix_left
#print axioms PNP.Pure.Balance.Collision.mix_right
#print axioms PNP.Pure.Balance.Collision.half_flip
#print axioms PNP.Pure.Balance.Collision.one_gap
#print axioms PNP.Pure.Balance.Collision.both_fail
#print axioms PNP.Pure.Balance.Collision.selector_spec
#print axioms PNP.Pure.Balance.Collision.in_one
#print axioms PNP.Pure.Balance.Collision.recognize_bit
#print axioms PNP.Pure.Balance.Collision.recognize_pair
#print axioms PNP.Pure.Balance.Collision.certs_apart
#print axioms PNP.Pure.Balance.Collision.one_bit
#print axioms PNP.Pure.Balance.Collision.exclusive
#print axioms PNP.Pure.Balance.Collision.single_left
#print axioms PNP.Pure.Balance.Collision.witness
#print axioms PNP.Pure.Balance.Collision.gap_counterexample
#print axioms PNP.Pure.Balance.Collision.eventual_failure
