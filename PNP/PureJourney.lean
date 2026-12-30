import PNP.PureVerifier

/-!
# Composing bounded fragments of a single-tape computation

A description of a tape is used only through pointwise reads. Each
fragment can start at any reachable configuration matching its premise.
-/

namespace PNP.Pure.Tape

variable {Q Γ : Type} {n i j k t s : Nat} {q r z : Q} {a b c : Nat → Γ}

def Matches (C : Config Q Γ) (q : Q) (i : Nat) (a : Nat → Γ) :=
  C.state = q ∧ C.head = i ∧ ∀ j, C.cells j = a j

def put (a : Nat → Γ) (i : Nat) (w : Γ) : Nat → Γ := fun j => if j = i then w else a j

theorem put_here (a : Nat → Γ) (i : Nat) (w : Γ) : put a i w i = w := ite_eq_left rfl

theorem put_away (a : Nat → Γ) (w : Γ) (h : j ≠ i) : put a i w j = a j := ite_eq_right h

structure Goes (M : Machine Q Γ) (q : Q) (i : Nat) (a : Nat → Γ)
    (r : Q) (j : Nat) (b : Nat → Γ) (t : Nat) : Prop where
  run : ∀ {n : Nat} {x : Word n} {u : Nat}, Matches (M.after x u) q i a →
    ∃ v, v ≤ u+t ∧ Matches (M.after x v) r j b

namespace Goes

variable {M : Machine Q Γ}

theorem same (M : Machine Q Γ) (q : Q) (i : Nat) (a : Nat → Γ) :
    Goes M q i a q i a 0 :=
  ⟨fun {_ _ u} h => ⟨u, Nat.le_refl _, h⟩⟩

theorem weaken (h : Goes M q i a r j b t) (le : t ≤ s) : Goes M q i a r j b s :=
  ⟨fun {_ _ _} begin => (h.run begin).elim fun v pair =>
    ⟨v, Nat.le_trans pair.1 (Nat.add_le_add_left le _), pair.2⟩⟩

theorem follow (h : Goes M q i a r j b t) (g : Goes M r j b z k c s) :
    Goes M q i a z k c (t+s) :=
  ⟨fun {_ _ _} begin => (h.run begin).elim fun _ step => (g.run step.2).elim fun w last =>
    ⟨w, Nat.le_trans last.1 (Nat.le_trans (Nat.add_le_add_right step.1 _)
      (Nat.le_of_eq (Nat.add_assoc _ _ _))), last.2⟩⟩

theorem change (h : Goes M q i a r j b t) (eq : ∀ u, b u = c u) :
    Goes M q i a r j c t :=
  ⟨fun {_ _ _} begin => (h.run begin).elim fun v step =>
    ⟨v, step.1, step.2.1, step.2.2.1, fun u => (step.2.2.2 u).trans (eq u)⟩⟩

theorem tick {w : Γ} {d : Move} (rule : M.rule q (a i) = ⟨r, w, d⟩) :
    Goes M q i a r (advance i d) (put a i w) 1 := by
  constructor
  intro n x u h
  let now := M.after x u
  have eq : M.rule now.state (now.cells now.head) = ⟨r, w, d⟩ :=
    (congr (congrArg M.rule h.1) ((congrArg now.cells h.2.1).trans (h.2.2 i))).trans rule
  refine ⟨u+1, Nat.le_refl _, congrArg Instruction.next eq,
    congr (congrArg advance h.2.1) (congrArg Instruction.move eq), ?_⟩
  intro j
  by_cases hit : j = i
  · exact (ite_eq_left (hit.trans h.2.1.symm)).trans
      ((congrArg Instruction.write eq).trans (ite_eq_left hit).symm)
  · exact (ite_eq_right (fun e => hit (e.trans h.2.1))).trans
      ((h.2.2 j).trans (put_away _ _ hit).symm)

theorem pass {d : Move} (rule : M.rule q (a i) = ⟨r, a i, d⟩) :
    Goes M q i a r (advance i d) a 1 :=
  (tick rule).change fun j =>
    if h : j = i then (ite_eq_left h).trans (congrArg a h.symm) else ite_eq_right h

theorem right (M : Machine Q Γ) (q : Q) (a : Nat → Γ) (le : i ≤ j)
    (rule : ∀ h, i ≤ h → h < j → M.rule q (a h) = ⟨q, a h, .right⟩) :
    Goes M q i a q j a j := by
  induction le with
  | refl => exact (same M q _ _).weaken (Nat.zero_le _)
  | @step j prev ih =>
    have prefixRun := ih (fun h ge lt => rule h ge (Nat.lt_succ_of_lt lt))
    exact prefixRun.follow (pass (rule j prev (Nat.lt_succ_self _)))

theorem left (M : Machine Q Γ) (q : Q) (a : Nat → Γ) (le : i ≤ j)
    (rule : ∀ h, i < h → h ≤ j → M.rule q (a h) = ⟨q, a h, .left⟩) :
    Goes M q j a q i a j := by
  induction le with
  | refl => exact (same M q _ _).weaken (Nat.zero_le _)
  | @step j prev ih =>
    have tail := ih (fun h gt lim => rule h gt (Nat.le_succ_of_le lim))
    have first := pass (rule (j+1) (Nat.succ_le_succ prev) (Nat.le_refl _))
    exact (first.follow tail).weaken (Nat.le_of_eq (Nat.add_comm _ _))

end Goes
end PNP.Pure.Tape

#print axioms PNP.Pure.Tape.Goes.follow
#print axioms PNP.Pure.Tape.Goes.tick
#print axioms PNP.Pure.Tape.Goes.right
#print axioms PNP.Pure.Tape.Goes.left
