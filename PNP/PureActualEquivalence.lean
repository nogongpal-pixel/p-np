import PNP.PureActualFill

/-!
# Absence in some positive table and absence from the actual record

The forward implication uses the inclusion of all real marks in every
admissible table. The reverse implication fills the witness with the
exact table and the independent index sheet. No double negation is
eliminated, and no uniqueness of an admissible table is assumed.
-/

namespace PNP.Pure.Tape.TraceBound.Actual

open PNP.Pure.Tape.Universal

variable {Q Γ : Type} {M : Machine Q Γ} {R m n g : Nat}

theorem field_length (space : 6*(n+1) ≤ m) : n+1 ≤ m :=
  Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ 5)) space

theorem packed_size (legal : Legal M R) (space : 6*(n+1) ≤ m) (g : Nat) :
    TableauProof.Fits M (packLength R m g) R n :=
  have le := Nat.le_of_succ_le (field_length space)
  ⟨Nat.le_trans (Nat.add_le_add le le) (source_bound R m g),legal.1,radius_bound _ _ _,legal.2⟩

theorem packed_iff (legal : Legal M R) (y : Word m)
    (space : 6*(n+1) ≤ m) (room : 2^(n+1) ≤ packLength R m g) :
    let L := packLength R m g
    let u := pack R (Index.describe M) y g
    (∃ f : Word (certSize L + Binary.span L),
      Binary.Good (append u f) (L+certSize L) L ∧
      Absent.Good (append u f) L R n ∧
      Absent.Missing (append u f) L R (L+certSize L) n) ↔
        ¬readRecord M (standard (code M R) n) n y = true := by
  let L := packLength R m g
  let u := pack R (Index.describe M) y g
  let x := standard (code M R) n
  have size := packed_size legal space g
  have len : n ≤ L := Nat.le_trans (Nat.le_add_right _ _) size.1
  have query : ∀ f : Word (certSize L + Binary.span L),
      Binary.Good (append u f) (L+certSize L) L →
      (Absent.Missing (append u f) L R (L+certSize L) n ↔
        ¬Absent.Marked (Absent.data' (append u f) L R)
          (digitWord y n 0) (digitWord y n 1) (digitWord y n 2) (digitWord y n 3)) :=
    fun f good => Absent.missing_iff (fun i hi =>
      (pack_fixed R (Index.describe M) y g f (Nat.lt_of_lt_of_le hi space)).1) good len room
  constructor
  · rintro ⟨f,sheet,table,missing⟩ bit
    exact (query f sheet).mp missing
      (bit_forces size (packed_program M R y g f) (packed_input M R y g f n) table room bit)
  · intro no
    let f := fill L (exactTable M x)
    have sheet := fill_sheet u (exactTable M x)
    have written := fill_record u R (exactTable M x)
    have table := record_good size (packed_program M R y g f) (packed_input M R y g f n) written
    exact ⟨f,sheet,table,(query f sheet).mpr fun hit => no (marked_bit written room hit)⟩

end PNP.Pure.Tape.TraceBound.Actual

#print axioms PNP.Pure.Tape.TraceBound.Actual.field_length
#print axioms PNP.Pure.Tape.TraceBound.Actual.packed_size
#print axioms PNP.Pure.Tape.TraceBound.Actual.packed_iff
