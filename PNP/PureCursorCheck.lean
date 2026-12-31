import PNP.PureCursor

/-!
# Bounded tests on the initial registers

A test restores the first k positions, may use higher positions
as scratch, and leaves all positions within the word boundaries.
The environment records the values of the preserved positions.
-/

namespace PNP.Pure.Tape.Cursor

abbrev Pred := ∀ n, Word n → Store → Prop

structure Match (n k : Nat) (e s : Store) : Prop where
  bound : ∀ i, s i ≤ n
  same : ∀ i, i < k → s i = e i

def Takes {n : Nat} (x : Word n) (c : Cmd) (s u : Store) (b : Bool) (t : Nat) :=
  ∃ j, j ≤ t ∧ Exec x c s u b j

def Checks (k : Nat) (P : Pred) :=
  ∃ c t, Poly t ∧ ∀ n (x : Word n) (e s : Store), Match n k e s →
    ∃ u b, Takes x c s u b (t n) ∧ Match n k e u ∧ (P n x e ↔ b = true)

variable {n k t a z : Nat} {s u v e : Store} {x : Word n} {c l r : Cmd} {b f : Bool}

theorem Takes.grow (h : Takes x c s u b t) (le : t ≤ a) : Takes x c s u b a :=
  h.elim fun j hj => ⟨j,Nat.le_trans hj.1 le,hj.2⟩

theorem Takes.branch (h : Takes x c s u b t) (h' : Takes x (select b l r) u v f a) :
    Takes x (.branch c l r) s v f (t+a+1) :=
  h.elim fun _ hc => h'.elim fun _ hg =>
    ⟨_,Nat.succ_le_succ (Nat.add_le_add hc.1 hg.1),.branch hc.2 hg.2⟩

end PNP.Pure.Tape.Cursor

#print axioms PNP.Pure.Tape.Cursor.Takes.grow
#print axioms PNP.Pure.Tape.Cursor.Takes.branch
