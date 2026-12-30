import PNP.PureLiftCode

/-!
# Recovering the original verification problem

The same transformed machine works at every length, independent of
the polynomial describing the number of certificate bits.
-/

namespace PNP.Pure.Tape.Lift

variable {n m i k : Nat}

theorem legal (u : Stream) (b : Bool) (i k : Nat)
    (ok : ∀ j, i ≤ j → j < i+k → valid (tag u (3*j)) = true) :
    tagsFrom u b i k = b := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    have yes := ok i (Nat.le_refl _) (Nat.lt_add_of_pos_right (Nat.zero_lt_succ _))
    exact (ite_eq_left yes).trans <| ih (i+1) fun j lo hi =>
      ok j (Nat.le_of_succ_le lo) (Nat.lt_of_lt_of_eq hi (Nat.succ_add i k))

abbrev received (x : Word n) (y : Word (width n m)) :=
  emitted (width n m + width n m) (stream (append (encode x m) y))

theorem receive_at (x : Word n) (y : Word (width n m)) (h : i < n+m) :
    received x y i =
      select (symbol x i) (stream y (minus (width n m) (3*(i+1)))) := by
  unfold received emitted
  rw [read_label _ _ h, cert_cell (encode x m) y (full_tag (Nat.le_refl _) h)]

theorem receive_input (x : Word n) (y : Word (width n m)) (h : i < n) :
    received x y i = x ⟨i,h⟩ := by
  rw [receive_at _ _ (Nat.lt_add_right m h)]
  unfold symbol
  rw [dite_eq_left h, fixed_read]

theorem receive_cert (x : Word n) (y : Word (width n m)) (h : i < m) :
    received x y (n+i) = project y ⟨i,h⟩ := by
  rw [receive_at _ _ (Nat.add_lt_add_left h n)]
  unfold symbol
  rw [dite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right _ _)), hole_read]
  rfl

theorem receive_all (x : Word n) (y : Word (width n m)) :
    Same (takeWord (received x y) (n+m)) (append x (project y)) := by
  intro i
  apply Eq.trans _ (in_word _ i.isLt)
  change received x y i.val = stream (append x (project y)) i.val
  rcases Nat.lt_or_ge i.val n with lt | le
  · exact (receive_input x y lt).trans <|
      (in_word x lt).symm.trans (stream_left x (project y) lt).symm
  · obtain ⟨j,eq⟩ := difference le
    have lt := Nat.lt_of_add_lt_add_left (Nat.lt_of_le_of_lt (Nat.le_of_eq eq.symm) i.isLt)
    rw [eq]
    exact (receive_cert x y lt).trans <|
      (in_word (project y) lt).symm.trans (stream_right x (project y) lt).symm

variable {Q Γ : Type} (M : Machine Q Γ) {T : Nat → Nat} {V : Family}

theorem decode (poly : Poly T) (decides : M.Decides T V)
    (x : Word n) (y : Word (width n m)) :
    (machine M).result (append (encode x m) y) (clock T (width n m + width n m)) =
      M.result (append x (project y)) (T (n+m)) := by
  have sem := (semantics M poly decides (append (encode x m) y)
    (d := 0) (twice_three (n+m)) (by decide)).2
  apply sem.trans
  unfold meaning
  have ok : ∀ j, 0 ≤ j → j < 0+(n+m) →
      valid (tag (stream (append (encode x m) y)) (3*j)) = true := by
    intro j _ lt
    rw [read_label _ _ (Nat.lt_of_lt_of_eq lt (Nat.zero_add _))]
    exact symbol_ok _ _
  exact (legal _ _ _ _ ok).trans <| (ite_eq_left rfl).trans (result_eq M (receive_all x y) _)

theorem projects (poly : Poly T) (decides : M.Decides T V) (x : Word n) (m : Nat) :
    raised M T (width n m) (encode x m) ↔ ∃ z : Word m, V (n+m) (append x z) := by
  constructor
  · intro yes
    obtain ⟨y, accept⟩ := yes
    exact ⟨project y, (decides _ _).2.mpr ((decode M poly decides x y).symm.trans accept)⟩
  · intro yes
    obtain ⟨z, accept⟩ := yes
    have same := same_append (x := x) (x' := x) (fun _ => rfl) (onto n z)
    exact ⟨supply n z, (decode M poly decides x (supply n z)).trans
      ((result_eq M same _).trans ((decides _ _).2.mp accept))⟩

def Embeds (F G : Family) (q : Nat → Nat) :=
  ∀ n (x : Word n), F n x ↔ G (width n (q n)) (encode x (q n))

theorem raise_language {F : Family} (h : InNP F) :
    ∃ G q, InNP G ∧ (∀ n, Increasing (G n)) ∧ Poly q ∧ Embeds F G q := by
  obtain ⟨V, q, verifierP, qpoly, spec⟩ := h
  obtain ⟨_, _, A, time, poly, decides⟩ := verifierP
  exact ⟨raised A time, q, raised_np A poly decides, increasing A poly decides, qpoly,
    fun n x => (spec n x).trans (projects A poly decides x (q n)).symm⟩

end PNP.Pure.Tape.Lift

#print axioms PNP.Pure.Tape.Lift.legal
#print axioms PNP.Pure.Tape.Lift.receive_all
#print axioms PNP.Pure.Tape.Lift.decode
#print axioms PNP.Pure.Tape.Lift.projects
#print axioms PNP.Pure.Tape.Lift.raise_language
