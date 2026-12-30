import PNP.PureBalanceOverlap

/-!
# A trade-off between certificate bits and accuracy

d is a positive number of groups. Each group has at most b witnesses.
As long as union within a group is cheap, a classifier unambiguous on
the marked negatives has accuracy less than 1/2 + d/(2K) on the largest
layer. Unambiguity on the marked positives gives the reverse bound.
-/

namespace PNP.Pure.Balance

open Tape Vote

variable {n m b d v : Nat} {V : Family} {p : Program (Fin (n+m))}
  {g : Word n → Bool} {A B : Batch (Fin n)}

def Marks (V : Family) (m : Nat) (g : Word n → Bool) :=
  ∀ x, (∃ y : Word m, V (n+m) (append x y)) ↔ g x = true

theorem recognizes_all (sol : Solves p (V (n+m))) (mark : Marks V m g) :
    Recognizes V (words m) g := by
  intro x
  refine Iff.trans ?_ (mark x)
  refine ⟨fun yes => yes.elim fun y h => ⟨y,h.2⟩, ?_⟩
  intro yes
  obtain ⟨y,hy⟩ := yes
  obtain ⟨z,mem,same⟩ := representatives y
  have eq := program_respects p (same_append (x := x) (x' := x) (fun _ => rfl) same)
  exact ⟨z,mem,(sol _).mpr (eq.trans ((sol _).mp hy))⟩

theorem small_mark (sol : Solves p (V (n+m))) (cost : p.size ≤ v)
    (len : B.length = massAt n)
    (low : ∀ r : Program (Fin n), r.size ≤ (v+1)*b →
      rate n * correct A B (output r) < (rate n+1)*massAt n)
    (T : Batch (Fin m)) (short : T.length ≤ b)
    (g : Word n → Bool) (spec : Recognizes V T g) : Gap A B g 1 := by
  obtain ⟨r,size,solves⟩ := unite p sol T
  have cheap := Nat.le_trans size (Nat.mul_le_mul (Nat.succ_le_succ cost) short)
  have eq : ∀ x, g x = output r x := fun x =>
    bool_agree ((spec x).symm.trans (solves x))
  exact (gap_score len).mpr <| Nat.lt_of_le_of_lt
    (Nat.le_of_eq (times rfl (same_score A B eq))) (low _ cheap)

theorem grouped (sol : Solves p (V (n+m))) (cost : p.size ≤ v) (mark : Marks V m g)
    (single : SingleOn V B m) (len : B.length = massAt n)
    (low : ∀ r : Program (Fin n), r.size ≤ (v+1)*b →
      rate n * correct A B (output r) < (rate n+1)*massAt n)
    (pos : 0 < d) (cap : 2^m ≤ d*b) :
    rate n * correct A B g < (rate n+d)*massAt n := by
  cases d with
  | zero => exact nomatch pos
  | succ j =>
    refine (gap_score len).mp <| block_gap single (small_mark sol cost len low)
      ?_ j (words m) (unique_words _) ((word_count m).symm ▸ cap) g (recognizes_all sol mark)
    intro T
    obtain ⟨r,_,h⟩ := unite p sol T
    exact ⟨output r,h⟩

theorem grouped_total (g : Word n → Bool) (good : Enough n (rate n+rate n) (turns n))
    (pos : 0 < d)
    (low : rate n * correct (positive n) (negative n) g < (rate n+d)*massAt n) :
    rate n * scoreOn g < (turns n+d)*(layer n).length := by
  obtain ⟨r,len,tail⟩ := leftover good
  have step : rate n + d + 1 ≤ (turns n + d) + (turns n + d) :=
    Nat.le_trans (Nat.add_le_add_left pos _) <|
      Nat.le_of_eq ((Nat.add_assoc _ _ _).trans (sum_grid _ _ _ _))
  calc
    rate n * scoreOn g ≤ _ := Nat.mul_le_mul_left _ (total_score g len)
    _ = _ := Nat.mul_add _ _ _
    _ < _ := Nat.add_lt_add low tail
    _ = _ := (Nat.succ_mul _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ step
    _ = _ := (product_sum _ _ _).trans (Nat.mul_add _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq len.symm))

theorem accuracy_trade (sol : Solves p (V (n+m))) (cost : p.size ≤ v) (mark : Marks V m g)
    (good : Enough n (rate n+rate n) (turns n))
    (pos : 0 < d) (cap : 2^m ≤ d*b)
    (room : Enough n (layerCost n ((v+1)*b)) (turns n)) :
    (SingleOn V (negative n) m →
      rate n * scoreOn g < (turns n+d)*(layer n).length) ∧
    (SingleOn V (positive n) m →
      rate n * scoreOn (fun x => !g x) < (turns n+d)*(layer n).length) := by
  have sides := counts (optimal room).2
  refine ⟨fun neg => grouped_total g good pos <|
      grouped sol cost mark neg sides.2 (fun r c => (hard_sample room r c).1) pos cap,
    fun yes => grouped_total _ good pos ?_⟩
  rw [swapped]
  exact grouped sol cost mark yes sides.1 (fun r c => (hard_sample room r c).2) pos cap

theorem grouped_charge (sol : Solves p (V (n+m))) (cost : p.size ≤ v) (mark : Marks V m g)
    (good : Enough n (rate n+rate n) (turns n))
    (pos : 0 < d) (cap : (2^m + d)*charge n v ≤ d*(turns n*turns n)) :
    (SingleOn V (negative n) m →
      rate n * scoreOn g < (turns n+d)*(layer n).length) ∧
    (SingleOn V (positive n) m →
      rate n * scoreOn (fun x => !g x) < (turns n+d)*(layer n).length) := by
  obtain ⟨b,hb,short,round⟩ := round_blocks pos (2^m)
  have room : b*charge n v ≤ turns n*turns n :=
    Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_of_eq (reassociate _ _ _).symm)
      (Nat.le_trans (Nat.mul_le_mul_right _ round) cap)) pos
  exact accuracy_trade sol cost mark good pos short (room_block hb room)

end PNP.Pure.Balance

#print axioms PNP.Pure.Balance.recognizes_all
#print axioms PNP.Pure.Balance.small_mark
#print axioms PNP.Pure.Balance.grouped
#print axioms PNP.Pure.Balance.grouped_total
#print axioms PNP.Pure.Balance.accuracy_trade
#print axioms PNP.Pure.Balance.grouped_charge
