import PNP.PureLengthTransfer

/-!
# From a fixed machine and clock to the certificate polynomial

The finite resource parameter and header integer depend only on
the given machine. The padded horizon covers both constants, the
full original computation and twice the length of its input.
-/

namespace PNP.Pure.Tape.LengthCode

open Universal

variable {Q Γ : Type} (M : Machine Q Γ) {n m : Nat} {T q : Nat → Nat} {V : Family}

def radix (M : Machine Q Γ) := 2 + (M.states.length + M.symbols.length)

def extra (M : Machine Q Γ) := number M (radix M) + headSize (radix M)

def bound (T : Nat → Nat) (p : Nat) := T p + (p+p) + extra M

def adjusted (T q : Nat → Nat) (n : Nat) :=
  capacity M (radix M) n (q n) (bound M T (n+q n))

theorem time_le (T : Nat → Nat) (p : Nat) : T p ≤ bound M T p :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)

theorem sized (T : Nat → Nat) (p : Nat) : Enough M (bound M T p) (radix M) p := by
  have reserved : extra M ≤ bound M T p := Nat.le_add_left _ _
  have size : headSize (radix M) ≤ bound M T p := Nat.le_trans (Nat.le_add_left _ _) reserved
  have r := Nat.le_trans (Nat.le_succ (radix M)) (Nat.le_trans (head_long _) size)
  exact ⟨⟨Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _),
    Nat.le_add_right _ _, r,
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _),
    Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)⟩,
    Nat.le_trans (Nat.le_add_right _ _) reserved, size⟩

theorem bound_poly (h : Poly T) : Poly (bound M T) :=
  (h.add (Poly.variableN.add .variableN)).add (.constant (extra M))

theorem adjusted_poly (clock : Poly T) (len : Poly q) : Poly (adjusted M T q) :=
  have p := Poly.variableN.add len
  width_poly p ((bound_poly M clock).compose p) (radix M) (number M (radix M))

theorem observed (dec : M.Decides T V) (x : Word n) :
    V n x ↔ M.result x (bound M T n) = true :=
  have stable := M.stable x (dec n x).1 (time_le M T n)
  (dec n x).2.trans (bit_congr (congrArg M.accept stable).symm)

theorem prefix_witness (dec : M.Decides T V) (q : Nat → Nat) (x : Word n) (w : Word (q n)) :
    V (n+q n) (append x w) ↔
    ∃ y : Word (adjusted M T q n), Block y 0 w ∧
      verify (n+adjusted M T q n) (append x y) :=
  (observed M dec (append x w)).trans (witness_iff M (sized M T _) x w)

theorem projection (dec : M.Decides T V) (q : Nat → Nat) (x : Word n) :
    (∃ w : Word (q n), V (n+q n) (append x w)) ↔
    ∃ y : Word (adjusted M T q n), verify (n+adjusted M T q n) (append x y) := by
  refine Iff.trans ?_ (accepted_iff M (sized M T (n+q n)) x)
  exact ⟨fun yes => yes.elim fun w ok => ⟨w, (observed M dec (append x w)).mp ok⟩,
    fun yes => yes.elim fun w ok => ⟨w, (observed M dec (append x w)).mpr ok⟩⟩

end PNP.Pure.Tape.LengthCode

#print axioms PNP.Pure.Tape.LengthCode.time_le
#print axioms PNP.Pure.Tape.LengthCode.sized
#print axioms PNP.Pure.Tape.LengthCode.bound_poly
#print axioms PNP.Pure.Tape.LengthCode.adjusted_poly
#print axioms PNP.Pure.Tape.LengthCode.observed
#print axioms PNP.Pure.Tape.LengthCode.prefix_witness
#print axioms PNP.Pure.Tape.LengthCode.projection
