import PNP.PureActualTags

/-!
# Writing the execution table and the small-index sheet

Both parts use their original addressing schemes. The program and
the simulated input can be read independently of the appended suffix,
even if the requested input length is shorter than the header.
-/

namespace PNP.Pure.Tape.TraceBound.Actual

open PNP.Pure.Tape.Universal PNP.Pure.Tape.Lift

variable {Q Γ : Type} {L R n m K : Nat}

def fill (L : Nat) (T : Table) : Word (certSize L + Binary.span L) :=
  append (tile L T) (Binary.sheet L)

theorem fill_sheet (u : Word L) (T : Table) :
    Binary.Good (append u (fill L T)) (L+certSize L) L := by
  apply Binary.good_of_sheet
  intro j hj
  rw [Nat.add_assoc]
  exact (stream_right u (fill L T) (Nat.add_lt_add_left hj _)).trans
    (stream_right (tile L T) (Binary.sheet L) hj)

theorem fill_record (u : Word L) (R : Nat) (T : Table) :
    Written (Absent.data' (append u (fill L T)) L R) L T := by
  intro t q a p b w ht hq ha hp hb hw
  have bound := place_lt ht hq ha hp hb hw
  exact (stream_right u (fill L T) (Nat.lt_add_right (Binary.span L) bound)).trans
    ((stream_left (tile L T) (Binary.sheet L) bound).trans
      (tile_at L T ht hq ha hp hb hw))

theorem packed_program (M : Machine Q Γ) (R : Nat) (y : Word m) (g : Nat) (f : Word K) :
    ProgramAt (Absent.data' (append (pack R (Index.describe M) y g) f)
      (packLength R m g) R) R (Index.describe M) :=
  (pack_data R (Index.describe M) y g f).1

theorem packed_input (M : Machine Q Γ) (R : Nat) (y : Word m) (g : Nat) (f : Word K)
    (n : Nat) :
    SourceAt (Absent.data' (append (pack R (Index.describe M) y g) f)
      (packLength R m g) R) (standard (code M R) n) := by
  intro i hi
  refine Eq.trans ?_ (in_word (standard (code M R) n) hi).symm
  apply bool_agree
  refine Absent.source_iff.trans ?_
  constructor
  · intro h
    have eq := pack_header R (Index.describe M) y g f (Nat.lt_of_not_ge h.1)
    exact eq.symm.trans h.2
  · intro h
    have inside : ¬headSize R ≤ i :=
      fun ge => Bool.false_ne_true ((outside (code M R) i (Nat.not_lt_of_ge ge)).symm.trans h)
    exact ⟨inside,(pack_header R (Index.describe M) y g f (Nat.lt_of_not_ge inside)).trans h⟩

end PNP.Pure.Tape.TraceBound.Actual

#print axioms PNP.Pure.Tape.TraceBound.Actual.fill_sheet
#print axioms PNP.Pure.Tape.TraceBound.Actual.fill_record
#print axioms PNP.Pure.Tape.TraceBound.Actual.packed_program
#print axioms PNP.Pure.Tape.TraceBound.Actual.packed_input
