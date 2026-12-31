import PNP.PureBranchEdit

/-!
# Discarding the final input bit

The machine locates the first blank, moves left once and erases that
cell. On an empty word the clamped left move leaves a blank at zero.
The time bound also covers this case.
-/

namespace PNP.Pure.Tape.Branch.Edit

variable {Q Γ : Type} {n : Nat} (M : Machine Q Γ)

def erased (x : Word n) :=
  put (seeded M x) n.pred (write (seeded M x n.pred) M.blank)

theorem erase_tracks (x : Word n) :
    Tracks (direct M none) (erased M x) (M.load (short x)).cells := by
  intro i
  refine ⟨True.intro,?_⟩
  change (erased M x i).2.2 = (M.load (short x)).cells i
  unfold erased
  rcases Nat.lt_or_ge i n.pred with lt | ge
  · have low := Nat.lt_of_lt_of_le lt (Nat.pred_le _)
    have cell : (M.load (short x)).cells i = M.code (Lift.stream x i) := dite_eq_left lt
    rw [put_away _ _ (Nat.ne_of_lt lt),cell,Lift.in_word x low]
    exact congrArg Prod.snd (inside M x low)
  · have cell : (M.load (short x)).cells i = M.blank := dite_eq_right (Nat.not_lt_of_ge ge)
    rw [cell]
    rcases Nat.lt_or_eq_of_le ge with gt | eq
    · have len : ∀ m : Nat, m ≤ m.pred+1
        | 0 => Nat.zero_le _
        | _+1 => Nat.le_refl _
      rw [put_away _ _ (Ne.symm (Nat.ne_of_lt gt))]
      exact congrArg Prod.snd (outside M x (Nat.le_trans (len n) gt))
    · subst i
      rw [put_here]
      rfl

theorem trim_launch (x : Word n) :
    Launch (direct M none) x (short x) (1+n+1+1+(n+1)) := by
  let a := seeded M x
  have scan : Goes (machine M none) (.inl .seek) 0 a (.inl .seek) n a n := by
    apply Goes.right _ _ _ (Nat.zero_le _)
    intro j _ lt
    exact congrArg (seek (Q := Q) (a j)) (congrArg Prod.fst (inside M x lt))
  have turn : Goes (machine M none) (.inl .seek) n a (.inl .erase) n.pred a 1 :=
    Goes.pass (d := .left) (congrArg (seek (Q := Q) (a n))
      (congrArg Prod.fst (outside M x (Nat.le_refl _))))
  have erase : Goes (machine M none) (.inl .erase) n.pred a (.inl .home) n.pred (erased M x) 1 :=
    Goes.tick (d := .stay) rfl
  have back := return_home M none ((origin M x).saved n.pred M.blank) n.pred
  exact ⟨erased M x,((((boot M none x).follow scan).follow turn).follow erase).follow
    (back.weaken (Nat.succ_le_succ (Nat.pred_le n))),erase_tracks M x⟩

theorem trimmed_p {V : Family} (h : InP V) : InP (trimmed V) := by
  obtain ⟨Q,Γ,A,T,poly,ok⟩ := h
  have p := Poly.variableN
  have one := Poly.constant 1
  have cost := (((one.add p).add one).add one).add (p.add one)
  exact ⟨_,_,machine A none,_,cost.add poly,fun n x =>
    (trim_launch A x).decides ok (Nat.add_le_add_left (lengths_increase poly (Nat.pred_le _)) _)⟩

end PNP.Pure.Tape.Branch.Edit

#print axioms PNP.Pure.Tape.Branch.Edit.erase_tracks
#print axioms PNP.Pure.Tape.Branch.Edit.trim_launch
#print axioms PNP.Pure.Tape.Branch.Edit.trimmed_p
