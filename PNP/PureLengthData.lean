import PNP.PureLengthSize

/-!
# A verifier determined by the total length

The word contains, in order, the original input, the old certificate,
a tableau and a binary sheet. An unused suffix fills the chosen width.
The input to the simulated machine consists of the first p positions.
Its program is read from row I of the checked sheet.
-/

namespace PNP.Pure.Tape.LengthCode

open Universal TraceBound

def base (p L : Nat) := p + certSize L

def row (p L I : Nat) := Binary.slot (base p L) L I

def record {N : Nat} (z : Word N) (p L R h : Nat) : Data :=
  { DiagonalTime.ports z L R p with
    program := fun t q a u b w => Lift.stream z (h + spot R t q a u b w) }

def Test {N : Nat} (z : Word N) (p L R I : Nat) :=
  Binary.Good z (base p L) L ∧
  DiagonalTime.Run (record z p L R (row p L I)) L R p

def verify : Family :=
  fun N z => ∃ n, n ≤ N ∧ ∃ p, p ≤ N ∧ ∃ L, L ≤ N ∧ ∃ R, R ≤ N ∧ ∃ I, I ≤ N ∧
    total n p L R I = N ∧ Test z p L R I

variable {N n p L R I : Nat} {z : Word N}

theorem verify_iff (eq : total n p L R I = N) : verify N z ↔ Test z p L R I := by
  constructor
  · rintro ⟨_, _, _, _, _, _, _, _, _, _, len, test⟩
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := split (len.trans eq.symm)
    exact test
  · intro test
    obtain ⟨u, v, b, r, j⟩ := fields eq
    exact ⟨n, u, p, v, L, b, R, r, I, j, eq, test⟩

theorem at_width (x : Word n) (y : Word (width n p L R I)) :
    verify (n+width n p L R I) (append x y) ↔ Test (append x y) p L R I :=
  verify_iff (show total n p L R I = n+width n p L R I from rfl)

def headerId (R : Nat) (d : Index.Description) := TraceBound.value (headerWord R d)

theorem read_header {d : Index.Description}
    (hi : headerId R d ≤ L) (hr : headSize R ≤ L) (good : Binary.Good z (base p L) L) :
    ProgramAt (record z p L R (row p L (headerId R d))) R d := by
  intro t q a u b w ht hq ha hu hb hw
  have j := spot_lt ht hq ha hu hb hw
  have id_le := Nat.le_trans hi (Nat.le_add_right _ L)
  have digit := Binary.good_bits good id_le (Nat.le_trans (Nat.le_of_lt j) hr)
  exact digit.trans ((dig_value (headerWord R d) _).trans (header_at d ht hq ha hu hb hw))

end PNP.Pure.Tape.LengthCode

#print axioms PNP.Pure.Tape.LengthCode.verify_iff
#print axioms PNP.Pure.Tape.LengthCode.at_width
#print axioms PNP.Pure.Tape.LengthCode.read_header
