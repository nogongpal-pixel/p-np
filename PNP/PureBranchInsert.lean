import PNP.PureBranchEdit

/-!
# Prefixing a fixed selector

The carry state holds the bit to be written next. After the final
write the data track contains the requested bit followed by the
original input, including for the empty input.
-/

namespace PNP.Pure.Tape.Branch.Edit

variable {Q Γ : Type} {n i : Nat} {M : Machine Q Γ} {a : Nat → Cell Γ}
variable {b : Bool} {x : Word n}

def Ready (M : Machine Q Γ) (b : Bool) (x : Word n) (i : Nat) (a : Nat → Cell Γ) :=
  Origin a ∧ (∀ j, i ≤ j → a j = seeded M x j) ∧
    ∀ j, j < i → (a j).2.2 = M.code (lead b x j)

def fill (M : Machine Q Γ) (b : Bool) (x : Word n) (i : Nat) (a : Nat → Cell Γ) :=
  put a i (write (a i) (M.code (lead b x i)))

theorem Ready.next (h : Ready M b x i a) : Ready M b x (i+1) (fill M b x i a) := by
  refine ⟨h.1.saved _ _,?_,?_⟩
  · intro j high
    have ne : j ≠ i := Ne.symm (Nat.ne_of_lt high)
    exact (put_away _ _ ne).trans (h.2.1 j (Nat.le_of_succ_le high))
  · intro j low
    unfold fill
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ low) with lt | eq
    · rw [put_away _ _ (Nat.ne_of_lt lt)]
      exact h.2.2 _ lt
    · subst j
      rw [put_here]
      rfl

variable (M) (b) (x)

theorem sweep (le : i ≤ n) :
    ∃ a, Goes (machine M (some b)) (.inl (.carry b)) 0 (seeded M x)
      (.inl (.carry (lead b x i))) i a i ∧ Ready M b x i a := by
  induction i with
  | zero =>
    exact ⟨_,Goes.same _ _ _ _,origin M x,fun _ _ => rfl,
      fun _ low => False.elim (Nat.not_lt_zero _ low)⟩
  | succ i ih =>
    obtain ⟨a,path,ready⟩ := ih (Nat.le_of_succ_le le)
    have letter : (a i).2.1 = some (lead b x (i+1)) :=
      (congrArg (fun z => z.2.1) (ready.2.1 _ (Nat.le_refl _))).trans
        ((congrArg Prod.fst (inside M x le)).trans (congrArg some (Lift.in_word x le).symm))
    exact ⟨fill M b x i a,path.follow
      (Goes.tick (d := .right) (congrArg (carry M (a i) (lead b x i)) letter)),ready.next⟩

theorem insert_tracks (ok : Ready M b x (n+1) a) :
    Tracks (direct M (some b)) a (M.load (prepend b x)).cells := by
  intro j
  refine ⟨True.intro,?_⟩
  change (a j).2.2 = (M.load (prepend b x)).cells j
  by_cases lt : j < n+1
  · have cell : (M.load (prepend b x)).cells j = M.code (lead b x j) := dite_eq_left lt
    exact (ok.2.2 j lt).trans cell.symm
  · have ge := Nat.le_of_not_lt lt
    have cell : (M.load (prepend b x)).cells j = M.blank := dite_eq_right lt
    rw [ok.2.1 _ ge,cell]
    exact congrArg Prod.snd (outside M x (Nat.le_of_succ_le ge))

theorem insert_launch : Launch (direct M (some b)) x (prepend b x) (1+n+1+(n+1)) := by
  obtain ⟨a,path,ready⟩ := sweep M b x (Nat.le_refl _)
  have finish : (a n).2.1 = none :=
    (congrArg (fun z => z.2.1) (ready.2.1 _ (Nat.le_refl _))).trans
      (congrArg Prod.fst (outside M x (Nat.le_refl _)))
  have last : Goes (machine M (some b)) (.inl (.carry (lead b x n))) n a
      (.inl .home) n (fill M b x n a) 1 :=
    Goes.tick (d := .stay) (congrArg (carry M (a n) (lead b x n)) finish)
  exact ⟨_,(((boot M (some b) x).follow path).follow last).follow
    (return_home M (some b) ready.next.1 n),insert_tracks M b x ready.next⟩

theorem prepend_p {F : Family} (h : InP F) (b : Bool) :
    InP (fun n x => F (n+1) (prepend b x)) := by
  obtain ⟨Q,Γ,A,T,poly,ok⟩ := h
  have p := Poly.variableN
  have one := Poly.constant 1
  have cost := ((one.add p).add one).add (p.add one)
  exact ⟨_,_,machine A (some b),_,cost.add (poly.compose (p.add one)),fun _ w =>
    (insert_launch A b w).decides ok (Nat.le_refl _)⟩

end PNP.Pure.Tape.Branch.Edit

#print axioms PNP.Pure.Tape.Branch.Edit.Ready.next
#print axioms PNP.Pure.Tape.Branch.Edit.sweep
#print axioms PNP.Pure.Tape.Branch.Edit.insert_tracks
#print axioms PNP.Pure.Tape.Branch.Edit.insert_launch
#print axioms PNP.Pure.Tape.Branch.Edit.prepend_p
