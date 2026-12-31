import PNP.PureLengthBlocks
import PNP.PureLengthVerifier

/-!
# Exact preservation of every old witness

The first m bits of the new certificate are the old certificate.
An old witness is accepted at the specified horizon if and only if
it extends to an accepted certificate at the encoded width.
-/

namespace PNP.Pure.Tape.LengthCode

open Universal

variable {Q Γ : Type} (M : Machine Q Γ) {n m L R : Nat}

def number (R : Nat) := headerId R (Index.describe M)

def capacity (R n m L : Nat) := width n (n+m) L R (number M R)

def Enough (L R p : Nat) :=
  TableauProof.Fits M L R p ∧ number M R ≤ L ∧ headSize R ≤ L

theorem reserve (R n m L : Nat) : m + reserved L ≤ capacity M R n m L :=
  old_space _ _ _ _ _

theorem recover (fit : Enough M L R (n+m)) (x : Word n) (w : Word m)
    (y : Word (capacity M R n m L)) (b : Block y 0 w)
    (yes : verify (n+capacity M R n m L) (append x y)) :
    M.result (append x w) L = true := by
  obtain ⟨good, run⟩ := (at_width x y).mp yes
  have table := read_header (d := Index.describe M) fit.2.1 fit.2.2 good
  exact DiagonalTime.sound M fit.1 table (source x b _ _ _) run

theorem extend (fit : Enough M L R (n+m)) (x : Word n) (w : Word m)
    (yes : M.result (append x w) L = true) :
    ∃ y : Word (capacity M R n m L), Block y 0 w ∧
      verify (n+capacity M R n m L) (append x y) := by
  obtain ⟨y, b, written, sheet⟩ :=
    fill w L (DiagonalTime.plain M (append x w)) (reserve M R n m L)
  have good := copy_sheet x sheet
  have table := read_header (d := Index.describe M) fit.2.1 fit.2.2 good
  exact ⟨y, b, (at_width x y).mpr ⟨good, DiagonalTime.complete M fit.1 table
    (source x b _ _ _) (copy_table x written _ _) yes⟩⟩

theorem witness_iff (fit : Enough M L R (n+m)) (x : Word n) (w : Word m) :
    M.result (append x w) L = true ↔
    ∃ y : Word (capacity M R n m L), Block y 0 w ∧
      verify (n+capacity M R n m L) (append x y) :=
  ⟨extend M fit x w, fun p => p.elim fun y parts => recover M fit x w y parts.1 parts.2⟩

theorem accepted_iff (fit : Enough M L R (n+m)) (x : Word n) :
    (∃ w : Word m, M.result (append x w) L = true) ↔
    ∃ y : Word (capacity M R n m L), verify (n+capacity M R n m L) (append x y) := by
  constructor
  · rintro ⟨w, yes⟩
    obtain ⟨y, _, ok⟩ := extend M fit x w yes
    exact ⟨y, ok⟩
  · rintro ⟨y, ok⟩
    have le := Nat.le_trans (Nat.le_add_right _ _) (reserve M R n m L)
    obtain ⟨w, b⟩ := cut y le
    exact ⟨w, recover M fit x w y b ok⟩

end PNP.Pure.Tape.LengthCode

#print axioms PNP.Pure.Tape.LengthCode.reserve
#print axioms PNP.Pure.Tape.LengthCode.recover
#print axioms PNP.Pure.Tape.LengthCode.extend
#print axioms PNP.Pure.Tape.LengthCode.witness_iff
#print axioms PNP.Pure.Tape.LengthCode.accepted_iff
