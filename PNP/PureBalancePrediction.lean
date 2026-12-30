import PNP.PureBalanceFamily

/-!
# General-circuit accuracy on one fixed balanced sample at each length

On the two lists of M points, bounding both scores by
(1 + 1/(2K)) M gives an absolute agreement advantage below
1/(4K). Here K = 2^floor(n/4). The proof uses only integers.
-/

namespace PNP.Pure.Balance

open Tape Cycle

variable {n s k e i r w : Nat} {A B : Batch (Fin n)} {f g : Word n → Bool}

theorem replace_on (on : On i A) (eq : ∀ x, wt x = i → f x = g x) :
    hits A f = hits A g := by
  induction A with
  | nil => rfl
  | cons x l ih =>
    exact add_eq (ih (fun y hy => on y (.tail _ hy))) (congrArg bit (eq x (on _ (.head _))))

theorem general_step (src : On i A) (dst : On i B) (step : Within s A B e)
    (p : Program (Fin n)) (size : layerCost n p.size ≤ s) :
    hits A (output p) ≤ hits B (output p) + e := by
  obtain ⟨h,fit,eq⟩ := on_layer (index n) p i
  have le : layerCost (positions n).length p.size ≤ s :=
    Nat.le_trans (Nat.le_of_eq (congrArg (fun a => layerCost a p.size) (positions_length n))) size
  exact Nat.le_trans (Nat.le_of_eq (replace_on src eq).symm) <|
    Nat.le_trans (step h (fit.weaken le)) (Nat.le_of_eq (add_eq (replace_on dst eq) rfl))

def correct (A B : Batch (Fin n)) (g : Word n → Bool) := hits A g + Cone.misses B g

theorem count_good (h : hits A g ≤ hits B g + e) (eq : B.length = w) :
    correct A B g ≤ w + e :=
  Nat.le_trans (Nat.add_le_add_right h _) <|
    Nat.le_of_eq ((Nat.add_right_comm _ _ _).trans
      (add_eq ((Cone.partition B g).trans eq) rfl))

theorem predict_limit (h : hits A g ≤ hits B g + e) (eq : B.length = w) (slack : r*e < w) :
    r * correct A B g < (r+1)*w :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (count_good h eq)) <|
    Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.mul_add _ _ _)) <|
      Nat.lt_of_lt_of_eq (Nat.add_lt_add_left slack _) (Nat.succ_mul _ _).symm

def positive (n : Nat) := lhs (pairs n (budget n) (turns n))

def negative (n : Nat) := rhs (pairs n (budget n) (turns n))

def massAt (n : Nat) := amount n (budget n) (turns n)

def rate (n : Nat) := turns n+turns n

def NearHalf (g : Word n → Bool) :=
  rate n * correct (positive n) (negative n) g < (rate n+1)*massAt n ∧
  rate n * correct (negative n) (positive n) g < (rate n+1)*massAt n

theorem hard_sample (h : Enough n (layerCost n s) (turns n))
    (p : Program (Fin n)) (size : p.size ≤ s) : NearHalf (output p) := by
  have opt := optimal h
  have len := counts opt.2
  have on := included n (budget n) (turns n)
  have comp := compare opt.2 (Nat.zero_lt_succ _)
  have low := margin n (budget n) (Nat.zero_lt_succ (height n))
  have fit : layerCost n p.size ≤ budget n :=
    Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 size) _) opt.1
  exact ⟨predict_limit (general_step on.1 on.2 comp.1 p fit) len.2 low,
    predict_limit (general_step on.2 on.1 comp.2 p fit) len.1 low⟩

theorem accuracy {S : Nat → Nat} (h : Poly S) :
    ∃ m, ∀ n, m ≤ n → ∀ p : Program (Fin n), p.size ≤ S n → NearHalf (output p) :=
  (feasible h.layer).elim fun m all => ⟨m,fun n ge => hard_sample (all n ge)⟩

theorem available {S : Nat → Nat} (h : Poly S) :
    ∃ m, ∀ n, m ≤ n → 0 < massAt n ∧
      (positive n).length = massAt n ∧ (negative n).length = massAt n ∧
      ∀ p : Program (Fin n), p.size ≤ S n → NearHalf (output p) := by
  obtain ⟨m, all⟩ := feasible h.layer
  refine ⟨m, ?_⟩
  intro n ge
  have len := counts (optimal (all n ge)).2
  have hm := margin n (budget n) (Nat.zero_lt_succ (height n))
  exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) hm, len.1, len.2, hard_sample (all n ge)⟩

def Tracks (F : Family) :=
  ∀ m, ∃ n, m ≤ n ∧ Enough n 0 (turns n) ∧
    ∃ g : Word n → Bool, (∀ x, F n x ↔ g x = true) ∧ ¬NearHalf g

theorem same_score (A B : Batch (Fin n)) (eq : ∀ x, f x = g x) :
    correct A B f = correct A B g :=
  add_eq (Vote.hits_eq eq _) (Vote.hits_eq (fun x => congrArg Bool.not (eq x)) _)

theorem track_hard {F : Family} (track : Tracks F) : Escapes F := by
  intro S poly start
  obtain ⟨m, all⟩ := accuracy poly
  obtain ⟨n, ge, _, g, labelEq, advantage⟩ := track (m+start)
  refine ⟨n, Nat.le_trans (Nat.le_add_left _ _) ge, ?_⟩
  intro p cost solves
  have same : ∀ x, g x = output p x :=
    fun x => bool_agree ((labelEq x).symm.trans (solves x))
  apply advantage
  unfold NearHalf
  rw [same_score _ _ same, same_score _ _ same]
  exact all n (Nat.le_trans (Nat.le_add_right _ _) ge) p cost

theorem own_score (ready : Enough n 0 (turns n)) (spec : ∀ x, family n x ↔ g x = true) :
    correct (positive n) (negative n) g = massAt n + massAt n := by
  have len := counts (optimal ready).2
  have sides := labels n (budget n) (turns n)
  have a : hits (positive n) g = massAt n :=
    (Cone.full _ (fun x mem => (spec x).mp (sides.1 x mem))).trans len.1
  have b : Cone.misses (negative n) g = massAt n := by
    have eq := Cone.partition (negative n) g
    have zero : hits (negative n) g = 0 :=
      Cone.empty _ fun x mem bit => sides.2 x mem ((spec x).mpr bit)
    rw [zero, Nat.zero_add] at eq
    exact eq.trans len.2
  exact add_eq a b

theorem tracks_self : Tracks family := by
  obtain ⟨m, ready⟩ := feasible (Poly.constant 0)
  intro start
  let n := m+start
  have good := ready n (Nat.le_add_right _ _)
  obtain ⟨g, spec⟩ := labelled n
  refine ⟨n, Nat.le_add_left _ _, good, g, spec, ?_⟩
  intro near
  have bad := near.1
  rw [own_score good spec] at bad
  have high : rate n+1 ≤ rate n+rate n :=
    Nat.add_le_add_left (Nat.zero_lt_succ _) _
  have eq : (rate n + rate n)*massAt n = rate n * (massAt n + massAt n) :=
    (Nat.mul_comm _ _).trans <| (Nat.mul_add _ _ _).trans <|
      (add_eq (Nat.mul_comm _ _) (Nat.mul_comm _ _)).trans (Nat.mul_add _ _ _).symm
  exact Nat.not_le_of_lt bad (Nat.le_trans (Nat.mul_le_mul_right _ high) (Nat.le_of_eq eq))

theorem tracks_implies_separation {F : Family} (np : InNP F) (track : Tracks F) :
    ¬PeqNP := by
  intro eq
  obtain ⟨S, poly, small⟩ := p_subset_small ((eq F).mpr np)
  obtain ⟨n, _, hard⟩ := track_hard track S poly 0
  obtain ⟨p, cost, solves⟩ := small n
  exact hard p cost solves

end PNP.Pure.Balance

#print axioms PNP.Pure.Balance.general_step
#print axioms PNP.Pure.Balance.hard_sample
#print axioms PNP.Pure.Balance.accuracy
#print axioms PNP.Pure.Balance.available
#print axioms PNP.Pure.Balance.track_hard
#print axioms PNP.Pure.Balance.own_score
#print axioms PNP.Pure.Balance.tracks_self
#print axioms PNP.Pure.Balance.tracks_implies_separation
