import PNP.PurePadSeed

/-!
# Bounded fragments with an arbitrary initial configuration

The initial configuration may already carry a marked prefix. This
is the analogue of Goes for march in place of a standard input load.
-/

namespace PNP.Pure.Tape.Pad.Prefix

variable {Q Γ : Type} {M : Machine Q Γ} {i j k t s : Nat}
variable {q r z : Q} {a b c : Nat → Γ}

structure Walk (M : Machine Q Γ) (q : Q) (i : Nat) (a : Nat → Γ)
    (r : Q) (j : Nat) (b : Nat → Γ) (t : Nat) : Prop where
  run : ∀ {C : Config Q Γ} {u : Nat}, Matches (march M C u) q i a →
    ∃ v, v ≤ u+t ∧ Matches (march M C v) r j b

theorem Walk.begin (h : Walk M q i a r j b t) {C : Config Q Γ} (init : Matches C q i a) :
    ∃ v, v ≤ t ∧ Matches (march M C v) r j b :=
  (h.run (C := C) (u := 0) init).elim fun v hv =>
    ⟨v, Nat.le_trans hv.1 (Nat.le_of_eq (Nat.zero_add _)), hv.2⟩

theorem Walk.same (M : Machine Q Γ) (q : Q) (i : Nat) (a : Nat → Γ) :
    Walk M q i a q i a 0 := ⟨fun {_ u} h => ⟨u, Nat.le_refl _, h⟩⟩

theorem Walk.weaken (h : Walk M q i a r j b t) (le : t ≤ s) :
    Walk M q i a r j b s :=
  ⟨fun {_ _} init => (h.run init).elim fun v hv =>
    ⟨v, Nat.le_trans hv.1 (Nat.add_le_add_left le _), hv.2⟩⟩

theorem Walk.follow (h : Walk M q i a r j b t) (g : Walk M r j b z k c s) :
    Walk M q i a z k c (t+s) :=
  ⟨fun {_ _} init => (h.run init).elim fun _ first =>
    (g.run first.2).elim fun w last =>
      ⟨w, Nat.le_trans last.1 (Nat.le_trans (Nat.add_le_add_right first.1 _)
        (Nat.le_of_eq (Nat.add_assoc _ _ _))), last.2⟩⟩

theorem Walk.change (h : Walk M q i a r j b t) (eq : ∀ u, b u = c u) :
    Walk M q i a r j c t :=
  ⟨fun {_ _} init => (h.run init).elim fun v hv =>
    ⟨v,hv.1,hv.2.1,hv.2.2.1,fun u => (hv.2.2.2 u).trans (eq u)⟩⟩

theorem Walk.write {d : Move} (rule : M.rule q (a i) = ⟨r, b i, d⟩)
    (other : ∀ j, j ≠ i → a j = b j) :
    Walk M q i a r (advance i d) b 1 :=
  ⟨fun {C u} h =>
    let now := march M C u
    have eq : M.rule now.state (now.cells now.head) = ⟨r, b i, d⟩ :=
      (congr (congrArg M.rule h.1) ((congrArg now.cells h.2.1).trans (h.2.2 i))).trans rule
    have moved := congr (congrArg advance h.2.1) (congrArg Instruction.move eq)
    ⟨u+1, Nat.le_refl _, congrArg Instruction.next eq, moved,
      fun j =>
        if hit : j = i then
          (ite_eq_left (hit.trans h.2.1.symm)).trans
            ((congrArg Instruction.write eq).trans (congrArg b hit.symm))
        else
          (ite_eq_right (fun bad => hit (bad.trans h.2.1))).trans
            ((h.2.2 j).trans (other j hit))⟩⟩

theorem Walk.pass {d : Move} (rule : M.rule q (a i) = ⟨r, a i, d⟩) :
    Walk M q i a r (advance i d) a 1 :=
  write rule (fun _ _ => rfl)

theorem Walk.right (M : Machine Q Γ) (q : Q) (a : Nat → Γ) :
    ∀ j, (∀ h, h < j → M.rule q (a h) = ⟨q, a h, .right⟩) →
      Walk M q 0 a q j a j
  | 0, _ => same M q 0 a
  | j+1, rule =>
    (right M q a j (fun h lt => rule h (Nat.lt_succ_of_lt lt))).follow
      (pass (rule j (Nat.lt_succ_self _)))

theorem Walk.left (M : Machine Q Γ) (q : Q) (a : Nat → Γ) :
    ∀ j, (∀ h, 0 < h → h ≤ j → M.rule q (a h) = ⟨q, a h, .left⟩) →
      Walk M q j a q 0 a j
  | 0, _ => same M q 0 a
  | j+1, rule =>
    have first := pass (M := M) (i := j+1) (a := a)
      (rule (j+1) (Nat.zero_lt_succ _) (Nat.le_refl _))
    have rest := left M q a j (fun h pos le => rule h pos (Nat.le_succ_of_le le))
    (first.follow rest).weaken (Nat.le_of_eq (Nat.add_comm _ _))

end PNP.Pure.Tape.Pad.Prefix

#print axioms PNP.Pure.Tape.Pad.Prefix.Walk.run
#print axioms PNP.Pure.Tape.Pad.Prefix.Walk.begin
#print axioms PNP.Pure.Tape.Pad.Prefix.Walk.same
#print axioms PNP.Pure.Tape.Pad.Prefix.Walk.weaken
#print axioms PNP.Pure.Tape.Pad.Prefix.Walk.follow
#print axioms PNP.Pure.Tape.Pad.Prefix.Walk.change
#print axioms PNP.Pure.Tape.Pad.Prefix.Walk.write
#print axioms PNP.Pure.Tape.Pad.Prefix.Walk.pass
#print axioms PNP.Pure.Tape.Pad.Prefix.Walk.right
#print axioms PNP.Pure.Tape.Pad.Prefix.Walk.left
