import PNP.PureCursorRead
import PNP.PureCounter

/-!
# Location expressions

The numerical value may lie outside the input. Its graph on
valid positions must be testable in every larger context.
-/

namespace PNP.Pure.Tape.Cursor

structure Term (k : Nat) (f : Store → Nat) : Prop where
  stable : ∀ e i a, k ≤ i → f (write e i a) = f e
  graph : ∀ l, k ≤ l → ∀ j, j < l → Checks l (fun _ _ e => f e = e j)

theorem Term.weaken {k l : Nat} {f : Store → Nat} (h : Term k f) (le : k ≤ l) :
    Term l f :=
  ⟨fun e i a hi => h.stable e i a (Nat.le_trans le hi),
    fun d hd => h.graph d (Nat.le_trans le hd)⟩

end PNP.Pure.Tape.Cursor

#print axioms PNP.Pure.Tape.Cursor.Term.weaken
