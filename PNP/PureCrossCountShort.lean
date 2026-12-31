import PNP.PureCrossCountUnion

/-!
# Counting state sequences shorter than a threshold

With at most C states, the number of short lists is bounded by
the finite geometric sum for lengths 0 through L-1. Repetitions in
the original enumeration are harmless. The bound includes C = 0
and L = 0 and does not require decidable equality on states.
-/

namespace PNP.Pure.Tape.CrossCount

variable {Q : Type} {k C L : Nat}

def addHeads (states : List Q) (tails : List (List Q)) :=
  states.foldr (fun q rest => tails.map (q :: ·) ++ rest) []

theorem heads_length (tails : List (List Q)) :
    ∀ states : List Q, (addHeads states tails).length = tails.length * states.length
  | [] => rfl
  | q::states =>
    (append_size (tails.map (q :: ·)) (addHeads states tails)).trans <|
      (add_eq (mapped_length _ _) (heads_length tails states)).trans (Nat.add_comm _ _)

theorem heads_cover {q : Q} {s : List Q} {states : List Q} {tails : List (List Q)}
    (hq : q ∈ states) (hs : s ∈ tails) : q::s ∈ addHeads states tails :=
  List.Mem.rec (a := q) (motive := fun t _ => q::s ∈ addHeads t tails)
    (fun _ => List.mem_append_left _ (mapped_mem (q :: ·) hs))
    (fun _ {_} _ ih => List.mem_append_right _ ih) hq

def shortLists (states : List Q) (L : Nat) :=
  Nat.rec (motive := fun _ => List (List Q)) [] (fun _ prev => []::addHeads states prev) L

def capacity (C L : Nat) :=
  Nat.rec (motive := fun _ => Nat) 0 (fun _ prev => prev*C+1) L

theorem short_count (states : List Q) :
    ∀ L, (shortLists states L).length = capacity states.length L
  | 0 => rfl
  | L+1 => congrArg Nat.succ <| (heads_length (shortLists states L) states).trans
      (congrArg (· * states.length) (short_count states L))

theorem short_cover (states : List Q) (cover : ∀ q, q ∈ states) :
    ∀ L, ∀ s : List Q, s.length < L → s ∈ shortLists states L
  | 0, s, h => False.elim (Nat.not_lt_zero s.length h)
  | _+1, [], _ => .head _
  | L+1, q::s, h =>
    .tail _ (heads_cover (cover q) (short_cover states cover L s (Nat.lt_of_succ_lt_succ h)))

theorem capacity_mono {d : Nat} (le : d ≤ C) :
    ∀ L, capacity d L ≤ capacity C L
  | 0 => Nat.le_refl _
  | L+1 => Nat.succ_le_succ <| Nat.le_trans
      (Nat.mul_le_mul_right d (capacity_mono le L)) (Nat.mul_le_mul_left _ le)

theorem capacity_next (C : Nat) : ∀ L, capacity C (L+1) ≤ (C+1)^L
  | 0 => Nat.le_of_eq (congrArg Nat.succ (Nat.zero_mul C))
  | L+1 =>
    Nat.add_le_add (Nat.mul_le_mul_right C (capacity_next C L))
      (Nat.pow_pos (Nat.zero_lt_succ C))

theorem capacity_power (C : Nat) : ∀ L, capacity C L ≤ (C+1)^L
  | 0 => Nat.zero_le _
  | L+1 => Nat.le_trans (capacity_next C L)
      (Nat.pow_le_pow_right (Nat.zero_lt_succ _) (Nat.le_succ _))

theorem capacity_strict (two : 2 ≤ C) : ∀ L, capacity C L < C^L
  | 0 => Nat.lt_succ_self 0
  | L+1 => Nat.le_trans (Nat.add_le_add_left two (capacity C L*C)) <|
      Nat.le_trans (Nat.le_of_eq (Nat.succ_mul (capacity C L) C).symm)
        (Nat.mul_le_mul_right C (capacity_strict two L))

theorem short_exceptions (states : List Q) (cap : states.length ≤ C)
    (cover : ∀ q, q ∈ states) (t : Word k → List Q)
    (inj : ∀ x y, t x = t y → Same x y) (L : Nat) :
    Exceptions (fun x => L ≤ (t x).length) (capacity C L) :=
  ⟨List Q, shortLists states L, fun x s => t x = s,
    Nat.le_trans (Nat.le_of_eq (short_count states _)) (capacity_mono cap _),
    fun x => (Nat.lt_or_ge (t x).length L).elim
      (fun lt => .inr ⟨t x,short_cover states cover L _ lt,rfl⟩) .inl,
    fun x y _ hx hy => inj x y (hx.trans hy.symm)⟩

end PNP.Pure.Tape.CrossCount

#print axioms PNP.Pure.Tape.CrossCount.heads_length
#print axioms PNP.Pure.Tape.CrossCount.heads_cover
#print axioms PNP.Pure.Tape.CrossCount.short_count
#print axioms PNP.Pure.Tape.CrossCount.short_cover
#print axioms PNP.Pure.Tape.CrossCount.capacity_mono
#print axioms PNP.Pure.Tape.CrossCount.capacity_next
#print axioms PNP.Pure.Tape.CrossCount.capacity_power
#print axioms PNP.Pure.Tape.CrossCount.capacity_strict
#print axioms PNP.Pure.Tape.CrossCount.short_exceptions
