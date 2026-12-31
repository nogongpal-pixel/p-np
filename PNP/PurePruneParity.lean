import PNP.PurePruneSplit
import PNP.PureContextVar

/-!
# Selecting a verifier by the parity of the total length

The selector uses one bounded register j and tests j+j against the end
of the input. Both branches act on the original word. Complementation
flips only the acceptance flag and preserves the complete run.
-/

namespace PNP.Pure.Tape.Pruning

open Branch Constant

variable {F G V : Family} {Q Γ : Type} {n : Nat}

def inverted (A : Machine Q Γ) : Machine Q Γ :=
  { A with accept := fun q => !(A.accept q) }

theorem inverted_run (A : Machine Q Γ) (x : Word n) :
    ∀ t, (inverted A).after x t = A.after x t
  | 0 => rfl
  | t+1 => congrArg A.step (inverted_run A x t)

theorem opposite (h : InP F) : InP (fun l x => ¬F l x) := by
  obtain ⟨_, _, A, T, poly, ok⟩ := h
  refine ⟨_, _, inverted A, T, poly, ?_⟩
  intro l x
  obtain ⟨halt, ans⟩ := ok l x
  have run := inverted_run A x (T l)
  have out : (inverted A).result x (T l) = !(A.result x (T l)) :=
    congrArg (inverted A).accept (congrArg Config.state run)
  refine ⟨(congrArg A.halted (congrArg Config.state run)).trans halt, ?_⟩
  rw [out]
  cases bit : A.result x (T l) with
  | true =>
    exact ⟨fun no => (no (ans.mpr bit)).elim, fun yes => (Bool.false_ne_true yes).elim⟩
  | false =>
    exact ⟨fun _ => rfl, fun _ yes => Bool.false_ne_true (bit.symm.trans (ans.mp yes))⟩

theorem recover (h : InP F) (x : Word n) (p : ¬¬F n x) : F n x := by
  obtain ⟨_, _, A, T, _, ok⟩ := h
  have ans := (ok n x).2
  cases bit : A.result x (T n) with
  | true => exact ans.mpr bit
  | false => exact (p fun yes => Bool.false_ne_true (bit.symm.trans (ans.mp yes))).elim

theorem both (h : InP F) (g : InP G) : InP (fun l x => F l x ∧ G l x) := by
  refine transfer (opposite (union_p (opposite h) (opposite g))) ?_
  intro l x
  exact ⟨fun p c => c.elim (fun a => a p.1) (fun b => b p.2),
    fun p => ⟨recover h x (fun a => p (Or.inl a)), recover g x (fun b => p (Or.inr b))⟩⟩

def even (l : Nat) := ∃ j, j ≤ l ∧ j+j = l

theorem even_p : InP (fun l _ => even l) := by
  apply Cursor.Holds.closed
  unfold even
  apply Cursor.some_pos
  have j := (Cursor.current Cursor.emptyCtx).expr
  exact (j.add j).endAt

def dispatch (V W : Family) : Family :=
  fun l x => (even l ∧ V l x) ∨ (¬even l ∧ W l x)

theorem dispatch_p (h : InP F) (g : InP G) : InP (dispatch F G) :=
  union_p (both even_p h) (both (opposite even_p) g)

theorem dispatch_even (V W : Family) (x : Word n) (a : even n) :
    dispatch V W n x ↔ V n x :=
  ⟨fun p => p.elim And.right (fun q => (q.1 a).elim), fun b => Or.inl ⟨a,b⟩⟩

theorem dispatch_odd (V W : Family) (x : Word n) (a : ¬even n) :
    dispatch V W n x ↔ W n x :=
  ⟨fun p => p.elim (fun q => (a q.1).elim) And.right, fun b => Or.inr ⟨a,b⟩⟩

def select (V : Family) := dispatch V (trimmed V)

theorem select_p (h : InP V) : InP (select V) :=
  dispatch_p h (Edit.trimmed_p h)

end PNP.Pure.Tape.Pruning

#print axioms PNP.Pure.Tape.Pruning.inverted_run
#print axioms PNP.Pure.Tape.Pruning.opposite
#print axioms PNP.Pure.Tape.Pruning.recover
#print axioms PNP.Pure.Tape.Pruning.both
#print axioms PNP.Pure.Tape.Pruning.even_p
#print axioms PNP.Pure.Tape.Pruning.dispatch_p
#print axioms PNP.Pure.Tape.Pruning.dispatch_even
#print axioms PNP.Pure.Tape.Pruning.dispatch_odd
#print axioms PNP.Pure.Tape.Pruning.select_p
