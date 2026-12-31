import PNP.PureTerm

/-!
# Using a position expression in a fresh register

The graph describes only positions at most the word length. Substitution
therefore retains an explicit bound. A second substitution likewise
retains both bounds and leaves every old register available.
-/

namespace PNP.Pure.Tape.Cursor

variable {k i j : Nat} {f g : Store → Nat}

theorem Term.place {P : Pred} (a : Term k f) (test : Checks (k+1) P) :
    Checks k (fun n x e => f e ≤ n ∧ P n x (write e k (f e))) := by
  have graph := a.graph (k+1) (Nat.le_succ _) k (Nat.lt_succ_self _)
  apply (graph.and test).some.congr
  intro n x e _
  constructor
  · intro h
    exact ⟨f e,h.1,(a.stable e k (f e) (Nat.le_refl _)).trans (write_self ..).symm,h.2⟩
  · rintro ⟨v,bound,eq,p⟩
    have h : v = f e :=
      (write_self e k v).symm.trans (eq.symm.trans (a.stable e k v (Nat.le_refl _)))
    exact Eq.subst (motive := fun w => w ≤ n ∧ P n x (write e k w)) h ⟨bound,p⟩

theorem Term.observe (a : Term k f) (R : ∀ n, Word n → Nat → Prop)
    (test : Checks (k+1) (fun n x e => R n x (e k))) :
    Checks k (fun n x e => f e ≤ n ∧ R n x (f e)) := by
  apply (a.place test).congr
  intro n x e _
  rw [write_self]

theorem Term.pair (a : Term k f) (b : Term k g) (hj : j < k)
    (op : Nat → Nat → Nat)
    (test : Checks (k+2) (fun _ _ e => op (e k) (e (k+1)) = e j)) :
    Checks k (fun n _ e => f e ≤ n ∧ g e ≤ n ∧ op (f e) (g e) = e j) := by
  apply (a.place ((b.weaken (Nat.le_succ _)).place test)).congr
  intro n x e _
  let u := write e k (f e)
  let v := write u (k+1) (g u)
  have gu : g u = g e := b.stable e k (f e) (Nat.le_refl _)
  have left : v k = f e :=
    (write_ne u _ _ k (Nat.ne_of_lt (Nat.lt_succ_self k))).trans (write_self ..)
  have right : v (k+1) = g e := (write_self ..).trans gu
  have keep : v j = e j :=
    (write_ne u _ _ j (Nat.ne_of_lt (Nat.lt_succ_of_lt hj))).trans
      (write_ne _ _ _ j (Nat.ne_of_lt hj))
  change _ ↔ f e ≤ n ∧ g u ≤ n ∧ op (v k) (v (k+1)) = v j
  rw [left,right,keep,gu]

theorem Term.reg (hi : i < k) : Term k (fun e => e i) :=
  ⟨fun e j v hj => write_ne e j v i (Nat.ne_of_lt (Nat.lt_of_lt_of_le hi hj)),
    fun _ le _ lt => reg_eq (Nat.lt_of_lt_of_le hi le) lt⟩

theorem Term.zeroTest (a : Term k f) : Checks k (fun _ _ e => f e = 0) := by
  have test := a.observe (fun _ _ v => v = 0) (reg_zero (Nat.lt_succ_self _))
  exact test.congr fun n _ _ _ =>
    ⟨fun h => ⟨Nat.le_trans (Nat.le_of_eq h) (Nat.zero_le n),h⟩,And.right⟩

theorem Term.next (a : Term k f) : Term k (fun e => f e + 1) := by
  refine ⟨fun e i v hi => congrArg Nat.succ (a.stable e i v hi),?_⟩
  intro l lo j hj
  have test := reg_succ (Nat.lt_succ_self l) (Nat.lt_succ_of_lt hj)
  apply ((a.weaken lo).place test).congr
  intro n _ e valid
  rw [write_self,write_ne _ _ _ j (Nat.ne_of_lt hj)]
  exact ⟨fun h => ⟨Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_of_eq h) (valid j hj)),h⟩,
    And.right⟩

theorem Term.const (k n : Nat) : Term k (fun _ => n) := by
  induction n with
  | zero =>
    exact ⟨fun _ _ _ _ => rfl,fun _ _ _ hj =>
      (reg_zero hj).congr fun _ _ _ _ => ⟨Eq.symm,Eq.symm⟩⟩
  | succ n ih => exact ih.next

end PNP.Pure.Tape.Cursor

#print axioms PNP.Pure.Tape.Cursor.Term.place
#print axioms PNP.Pure.Tape.Cursor.Term.observe
#print axioms PNP.Pure.Tape.Cursor.Term.pair
#print axioms PNP.Pure.Tape.Cursor.Term.reg
#print axioms PNP.Pure.Tape.Cursor.Term.zeroTest
#print axioms PNP.Pure.Tape.Cursor.Term.next
#print axioms PNP.Pure.Tape.Cursor.Term.const
