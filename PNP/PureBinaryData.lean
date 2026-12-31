import PNP.PureTraceAddress
import PNP.PureContextVar

/-!
# Binary fields in a bounded word

The least significant bit is first. Each field uses n+1 bits so it can
represent the endpoint 2^n exactly. A separate array of n+n+1 fields
supports comparisons to small indices. All readouts use the zero extension
of the ambient word, even when a proposed starting point is out of range.
-/

namespace PNP.Pure.Tape.TraceBound.Binary

open PNP.Pure.Tape.Universal

variable {M : Nat}

def a (z : Word M) (i n : Nat) : Word (n+1) :=
  fun j => Lift.stream z (i+j.val)

def Equal (z : Word M) (n i j : Nat) : Prop :=
  value (a z i n) = value (a z j n)

def Next (z : Word M) (n i j : Nat) : Prop :=
  value (a z i n) + 1 = value (a z j n)

def LeTop (z : Word M) (n i : Nat) : Prop :=
  value (a z i n) ≤ 2^n

def AtTop (z : Word M) (n i : Nat) : Prop :=
  value (a z i n) = 2^n

def slot (t n q : Nat) := t+q*(n+1)

def span (n : Nat) := (n+n+1)*(n+1)

def Good (z : Word M) (t n : Nat) : Prop :=
  ∀ q, q ≤ n+n → value (a z (slot t n q) n) = q

def Small (z : Word M) (t n i q : Nat) : Prop :=
  Equal z n i (slot t n q)

def sheet (n : Nat) : Word (span n) :=
  fun j => dig (readDigit n j.val).1 (readDigit n j.val).2

theorem small_iff {z : Word M} {t n i q : Nat} (h : Good z t n) (le : q ≤ n+n) :
    Small z t n i q ↔ value (a z i n) = q :=
  ⟨fun eq => Eq.trans eq (h _ le),fun eq => eq.trans (h _ le).symm⟩

end PNP.Pure.Tape.TraceBound.Binary

#print axioms PNP.Pure.Tape.TraceBound.Binary.small_iff
