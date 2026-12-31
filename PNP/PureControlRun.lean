import PNP.PureControlMachine

/-!
# Simulation on a bounded set of input positions

The simulation relates stores pointwise on the finite key type. A source
test leaves the store unchanged. Its hardware step writes the old position
back with a stay move. Both are related, even at the two endpoints.
-/

namespace PNP.Pure.Tape.Cursor.ControlCode

variable {A : Block} {n : Nat} {x : Word n} {s u : Store} {p : Key A → Nat}
  {b : Bool} {k : Nat}

def Represents (A : Block) (p : Key A → Nat) (s : Store) :=
  ∀ i : Key A, p i = s i.val

theorem update_here (n : Nat) (s : Store) (i : Nat) (d : Option Move) :
    update n s i d i = Heads.shift n (s i) (motion d) := by
  cases d with
  | none => rfl
  | some _ => exact write_self _ _ _

theorem update_else (n : Nat) (s : Store) (i j : Nat) (d : Option Move) (h : j ≠ i) :
    update n s i d j = s j := by
  cases d with
  | none => rfl
  | some _ => exact write_ne _ _ _ _ h

def setPos (A : Block) (n : Nat) (p : Key A → Nat) (q : A.State) (d : Option Move) :=
  Heads.put (control A) p (address A q) (Heads.shift n (p (address A q)) (motion d))

theorem represents_set (same : Represents A p s) (n : Nat) (q : A.State) (d : Option Move) :
    Represents A (setPos A n p q d) (update n s (A.key q) d) := by
  intro j
  if eq : j = address A q then
    subst j
    have here : setPos A n p q d (address A q) =
        Heads.shift n (p (address A q)) (motion d) := ite_eq_left rfl
    exact here.trans ((congrArg (fun a => Heads.shift n a (motion d))
      (same (address A q))).trans (update_here n s (A.key q) d).symm)
  else
    have ne : j.val ≠ A.key q := fun h => eq (Fin.ext h)
    have other : setPos A n p q d j = p j := ite_eq_right eq
    exact other.trans ((same j).trans (update_else n s _ _ d ne).symm)

theorem next_eq (same : Represents A p s) (x : Word n) (q : A.State) :
    Heads.next (control A) x ⟨.inl q,p⟩ =
      ⟨(observe A x q s).1,setPos A n p q (observe A x q s).2⟩ := by
  have read : (control A).act (.inl q) (p (address A q) == 0)
      (Heads.look x (p (address A q))) = toAction (observe A x q s) := by
    rw [same (address A q)]
    rfl
  exact congrArg (fun v : Target A.State × Move =>
    Heads.Scene.mk v.1 (Heads.put (control A) p (address A q)
      (Heads.shift n (p (address A q)) v.2))) read

theorem realize {q : Target A.State} (h : Path A x q s k u b) (same : Represents A p s) :
    Heads.Run (control A) x ⟨q,p⟩ k b := by
  induction h generalizing p with
  | done => exact .done rfl
  | @step q s t u b _ ih =>
    apply Heads.Run.more rfl
    rw [next_eq same x q]
    exact ih (represents_set same _ _ _)

theorem run_from_zero {c : Cmd} (h : Exec x c (fun _ => 0) u b k) :
    ∃ j, j ≤ k ∧ Heads.Run (control (assemble c)) x
      (Heads.beginAt (control (assemble c))) j b := by
  obtain ⟨j,le,path⟩ := assembled h
  exact ⟨j,le,realize path (fun _ => rfl)⟩


end PNP.Pure.Tape.Cursor.ControlCode

#print axioms PNP.Pure.Tape.Cursor.ControlCode.update_here
#print axioms PNP.Pure.Tape.Cursor.ControlCode.update_else
#print axioms PNP.Pure.Tape.Cursor.ControlCode.represents_set
#print axioms PNP.Pure.Tape.Cursor.ControlCode.next_eq
#print axioms PNP.Pure.Tape.Cursor.ControlCode.realize
#print axioms PNP.Pure.Tape.Cursor.ControlCode.run_from_zero
