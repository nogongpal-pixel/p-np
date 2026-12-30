import PNP.PureBalanceArbitrary

/-!
# Adding block discrepancies in the presence of false positives

For an upper bound on accuracy, disjointness of accepting certificates
is needed only on the marked negative sample. A sound verifier has this
property there vacuously. An unambiguous verifier has it on both sides.
-/

namespace PNP.Pure.Balance

open Tape Vote

variable {n m d b : Nat} {V : Family} {L R : Batch (Fin m)}
  {A B : Batch (Fin n)} {g h f : Word n → Bool}

def SingleOn (V : Family) (B : Batch (Fin n)) (m : Nat) :=
  ∀ x ∈ B, ∀ y z : Word m,
    V (n+m) (append x y) → V (n+m) (append x z) → Same y z

def Recognizes (V : Family) (T : Batch (Fin m)) (g : Word n → Bool) :=
  ∀ x, accepts V T x ↔ g x = true

def Gap (A B : Batch (Fin n)) (g : Word n → Bool) (d : Nat) :=
  rate n * hits A g < rate n * hits B g + d * massAt n

theorem disassemble (u : Unique (L ++ R)) : Unique L ∧ Unique R ∧ Avoids L R := by
  induction L with
  | nil => exact ⟨True.intro,u,fun _ h => nomatch h⟩
  | cons x xs ih =>
    obtain ⟨a,c,e⟩ := ih u.2
    refine ⟨⟨fun y h => u.1 y (List.mem_append_left _ h),a⟩,c,?_⟩
    intro y hy z hz
    cases hy with
    | head => exact u.1 z (List.mem_append_right _ hz)
    | tail _ prev => exact e _ prev z hz

theorem sum_bits (a c : Bool) (no : a = true → c = true → False) :
    bit (a || c) = bit a + bit c :=
  match a,c with
  | false,false | false,true | true,false => rfl
  | true,true => False.elim (no rfl rfl)

theorem exact_or (g h : Word n → Bool) (B : Batch (Fin n))
    (no : ∀ x ∈ B, g x = true → h x = true → False) :
    hits B (fun x => g x || h x) = hits B g + hits B h := by
  induction B with
  | nil => rfl
  | cons x xs ih =>
    exact (add_eq (ih fun z hz => no z (.tail _ hz))
      (sum_bits _ _ (no x (.head _)))).trans (sum_grid _ _ _ _)

theorem pair_recognizes (a : Recognizes V L g) (c : Recognizes V R h)
    (all : Recognizes V (L ++ R) f) : ∀ x, f x = (g x || h x) := by
  intro x
  apply bool_agree
  refine ⟨fun yes => accept_append (fun z => (a z).mp) (fun z => (c z).mp) x
    ((all x).mpr yes), fun yes => (all x).mp ?_⟩
  exact ((or_bit _ _).mpr yes).elim
    (fun v => ((a x).mpr v).elim fun y hy => ⟨y, List.mem_append_left _ hy.1, hy.2⟩)
    (fun v => ((c x).mpr v).elim fun y hy => ⟨y, List.mem_append_right _ hy.1, hy.2⟩)

theorem pair_disjoint (sg : SingleOn V B m) (sep : Avoids L R)
    (a : Recognizes V L g) (c : Recognizes V R h) :
    ∀ x ∈ B, g x = true → h x = true → False :=
  fun x mem gy hy => ((a x).mpr gy).elim fun y yes => ((c x).mpr hy).elim fun z ok =>
    sep y yes.1 z ok.1 (sg x mem y z yes.2 ok.2)

theorem gap_join {j : Nat} (sg : SingleOn V B m) (sep : Avoids L R)
    (a : Recognizes V L g) (c : Recognizes V R h) (all : Recognizes V (L ++ R) f)
    (left : Gap A B g d) (right : Gap A B h j) : Gap A B f (d+j) := by
  have eq := pair_recognizes a c all
  have low := Nat.le_trans (Nat.le_of_eq (hits_eq eq A)) (or_hits g h A)
  have same := (hits_eq eq B).trans (exact_or g h B (pair_disjoint sg sep a c))
  unfold Gap at *
  rw [same, Nat.mul_add, product_sum]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ low) <|
    Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.mul_add _ _ _)) <|
      Nat.lt_of_lt_of_eq (Nat.add_lt_add left right) (sum_grid _ _ _ _)

theorem gap_score (len : B.length = massAt n) :
    Gap A B g d ↔ rate n * correct A B g < (rate n + d) * massAt n := by
  have part := (Cone.partition B g).trans len
  have eq : rate n * hits B g + d * massAt n + rate n * Cone.misses B g =
      (rate n + d) * massAt n :=
    (Nat.add_right_comm _ _ _).trans <| (add_eq
      ((Nat.mul_add _ _ _).symm.trans (times rfl part)) rfl).trans (product_sum _ _ _).symm
  unfold Gap correct
  rw [Nat.mul_add, ← eq]
  exact ⟨fun h => Nat.add_lt_add_right h _, Nat.lt_of_add_lt_add_right⟩

theorem block_gap (sg : SingleOn V B m)
    (low : ∀ T : Batch (Fin m), T.length ≤ b →
      ∀ g : Word n → Bool, Recognizes V T g → Gap A B g 1)
    (solutions : ∀ T : Batch (Fin m), ∃ g : Word n → Bool, Recognizes V T g) :
    ∀ (d : Nat) (T : Batch (Fin m)), Unique T → T.length ≤ (d+1)*b →
      ∀ f : Word n → Bool, Recognizes V T f → Gap A B f (d+1)
  | 0,T,_,short => low T (Nat.le_trans short (Nat.le_of_eq (Nat.one_mul _)))
  | d+1,T,u,short => by
    obtain ⟨L,R,eq,a,c⟩ := split_batch b T (Nat.le_trans short (Nat.le_of_eq (Nat.succ_mul _ _)))
    subst T
    obtain ⟨_,ur,disjoint⟩ := disassemble u
    obtain ⟨g,gl⟩ := solutions L
    obtain ⟨h,hr⟩ := solutions R
    intro f ok
    have both := gap_join sg disjoint gl hr ok (low L a g gl)
      (block_gap sg low solutions d R ur c h hr)
    exact (Nat.add_comm 1 (d+1)) ▸ both

end PNP.Pure.Balance

#print axioms PNP.Pure.Balance.disassemble
#print axioms PNP.Pure.Balance.sum_bits
#print axioms PNP.Pure.Balance.exact_or
#print axioms PNP.Pure.Balance.pair_recognizes
#print axioms PNP.Pure.Balance.pair_disjoint
#print axioms PNP.Pure.Balance.gap_join
#print axioms PNP.Pure.Balance.gap_score
#print axioms PNP.Pure.Balance.block_gap
