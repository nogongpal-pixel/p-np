import PNP.PureCrossSplice

/-!
# Total crossing cost

A transition can cross at most one cut. Summing the lengths of the
crossing sequences over any finite selection of distinct cuts therefore
costs at most the elapsed time, including runs with stationary moves.
-/

namespace PNP.Pure.Tape.Cross

variable {Q Γ : Type} {n a J t L : Nat}

def sum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => sum f k + f k

theorem sum_add {f g h : Nat → Nat} (eq : ∀ i, f i = g i + h i) :
    ∀ k, sum f k = sum g k + sum h k
  | 0 => rfl
  | k+1 => (add_eq (sum_add eq k) (eq k)).trans (Nat.add_add_add_comm _ _ _ _)

theorem sum_empty {f : Nat → Nat} :
    ∀ k, (∀ i, i < k → f i = 0) → sum f k = 0
  | 0, _ => rfl
  | k+1, h =>
    add_eq (sum_empty k (fun i lt => h i (Nat.lt_succ_of_lt lt))) (h k (Nat.lt_succ_self _))

theorem sum_single {f : Nat → Nat} (small : ∀ i, f i ≤ 1) :
    ∀ k, (∀ i j, i < j → j < k → f j ≠ 0 → f i = 0) → sum f k ≤ 1
  | 0, _ => Nat.zero_le _
  | k+1, h =>
    if last : f k = 0 then
      Nat.le_trans (Nat.le_of_eq (add_eq (rfl : sum f k = sum f k) last))
        (sum_single small k (fun i j lt bound => h i j lt (Nat.lt_succ_of_lt bound)))
    else
      have empty : sum f k = 0 :=
        sum_empty k (fun i lt => h i k lt (Nat.lt_succ_self _) last)
      Nat.le_trans (Nat.le_of_eq ((add_eq empty (rfl : f k = f k)).trans (Nat.zero_add _)))
        (small k)

theorem sum_lower {f : Nat → Nat} :
    ∀ k, (∀ j, j < k → L ≤ f j) → k*L ≤ sum f k
  | 0, _ => Nat.le_of_eq (Nat.zero_mul _)
  | k+1, h =>
    Nat.le_trans (Nat.le_of_eq (Nat.succ_mul k L)) (Nat.add_le_add
      (sum_lower k (fun j lt => h j (Nat.lt_succ_of_lt lt))) (h k (Nat.lt_succ_self _)))

variable (M : Machine Q Γ) (A : Config Q Γ)

def pulse (c : Nat) : Nat :=
  if side c A.head = side c (M.step A).head then 0 else 1

theorem pulse_one (c : Nat) : pulse M A c ≤ 1 :=
  if h : side c A.head = side c (M.step A).head then
    Nat.le_trans (Nat.le_of_eq (ite_eq_left h)) (Nat.zero_le _)
  else Nat.le_of_eq (ite_eq_right h)

theorem pulse_edge {c : Nat} (h : pulse M A c ≠ 0) : edge A.head (M.step A).head = c :=
  (movement M A (fun same => h (ite_eq_left same))).2

theorem pulse_sum (p : Nat → Nat) (different : ∀ i j, i < j → j < J → p i ≠ p j) :
    sum (fun i => pulse M A (p i)) J ≤ 1 :=
  sum_single (fun i => pulse_one M A (p i)) J fun i j lt bound positive =>
    if same : side (p i) A.head = side (p i) (M.step A).head then ite_eq_left same
    else False.elim (different i j lt bound
      ((movement M A same).2.symm.trans (pulse_edge M A positive)))

theorem step_length (c t : Nat) :
    (route M c (t+1) A).length = (route M c t (M.step A)).length + pulse M A c :=
  if same : side c A.head = side c (M.step A).head then
    (congrArg List.length (local_step M t same)).trans
      (congrArg (Nat.add (route M c t (M.step A)).length)
        (show pulse M A c = 0 from ite_eq_left same)).symm
  else
    (congrArg List.length (crossing_step M t same)).trans
      (congrArg (Nat.add (route M c t (M.step A)).length)
        (show pulse M A c = 1 from ite_eq_right same)).symm

theorem route_total (p : Nat → Nat) (different : ∀ i j, i < j → j < J → p i ≠ p j) :
    ∀ (t : Nat) (Z : Config Q Γ), sum (fun i => (route M (p i) t Z).length) J ≤ t
  | 0, _ => Nat.le_of_eq (sum_empty J (fun _ _ => rfl))
  | t+1, Z =>
    Nat.le_trans (Nat.le_of_eq (sum_add (fun i => step_length M Z (p i) t) J))
      (Nat.add_le_add (route_total p different t (M.step Z)) (pulse_sum M Z p different))

theorem selected (x : Word n) (p : Nat → Nat) (t : Nat)
    (different : ∀ i j, i < j → j < J → p i ≠ p j) :
    sum (fun i => (trace M x (p i) t).length) J ≤ t :=
  route_total M p different t (M.load x)

theorem total_le (x : Word n) (a J t : Nat) :
    sum (fun j => (trace M x (a+j) t).length) J ≤ t :=
  selected M x (fun j => a+j) t (fun _ _ lt _ => Nat.ne_of_lt (Nat.add_lt_add_left lt a))

theorem many {M : Machine Q Γ} {x : Word n}
    (h : ∀ j, j < J → L ≤ (trace M x (a+j) t).length) :
    J*L ≤ t :=
  Nat.le_trans (sum_lower J h) (total_le M x a J t)

end PNP.Pure.Tape.Cross

#print axioms PNP.Pure.Tape.Cross.sum_add
#print axioms PNP.Pure.Tape.Cross.sum_empty
#print axioms PNP.Pure.Tape.Cross.sum_single
#print axioms PNP.Pure.Tape.Cross.sum_lower
#print axioms PNP.Pure.Tape.Cross.pulse_one
#print axioms PNP.Pure.Tape.Cross.pulse_edge
#print axioms PNP.Pure.Tape.Cross.pulse_sum
#print axioms PNP.Pure.Tape.Cross.step_length
#print axioms PNP.Pure.Tape.Cross.route_total
#print axioms PNP.Pure.Tape.Cross.selected
#print axioms PNP.Pure.Tape.Cross.total_le
#print axioms PNP.Pure.Tape.Cross.many
