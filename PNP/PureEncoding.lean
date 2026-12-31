import PNP.PureEncodingLengths

/-!
# Independent access to program, input and tableau

The first two projections ignore an arbitrary suffix. The certificate
projection ignores an arbitrary prefix of the prescribed length. A fixed
input triple stores the source bit in position one. The first padding
triple, when present, sets position two.
-/

namespace PNP.Pure.Tape.Universal

open PNP.Pure.Tape.Lift

variable {n K i : Nat}

theorem pack_header (R : Nat) (d : Index.Description) (x : Word n) (m : Nat) (y : Word K)
    (hi : i < headSize R) :
    stream (append (pack R d x m) y) i = stream (headerWord R d) i :=
  (stream_left _ _ (Nat.lt_add_right _ hi)).trans (stream_left _ _ hi)

theorem pack_payload (R : Nat) (d : Index.Description) (x : Word n) (m : Nat) (y : Word K)
    (hi : i < width n m) :
    stream (append (pack R d x m) y) (headSize R + i) = line x i :=
  (stream_left _ _ (Nat.add_lt_add_left hi _)).trans
    ((stream_right (headerWord R d) (encode x m) hi).trans (in_word _ hi))

theorem pack_fields (R : Nat) (d : Index.Description) (x : Word n) (m : Nat) (y : Word K)
    (hi : i < n+m) :
    stream (append (pack R d x m) y) (headSize R + (3*i+1)) = (symbol x i).2.1 ∧
    stream (append (pack R d x m) y) (headSize R + (3*i+2)) = (symbol x i).2.2 :=
  have room : 3*i+2 < width n m := full_tag (Nat.le_refl _) hi
  ⟨(pack_payload R d x m y (Nat.le_of_succ_le room)).trans
      (at_digit x i 1 (by decide)),
   (pack_payload R d x m y room).trans (at_digit x i 2 (by decide))⟩

theorem pack_fixed (R : Nat) (d : Index.Description) (x : Word n) (m : Nat) (y : Word K)
    (hi : i < n) :
    stream (append (pack R d x m) y) (headSize R + (3*i+1)) = stream x i ∧
    stream (append (pack R d x m) y) (headSize R + (3*i+2)) = false := by
  have fields := pack_fields R d x m y (Nat.lt_add_right m hi)
  have sym : symbol x i = fixed (x ⟨i,hi⟩) := dite_eq_left hi
  rw [sym] at fields
  exact ⟨fields.1.trans (in_word x hi).symm,fields.2⟩

theorem pack_header_ok (R : Nat) (d : Index.Description) (x : Word n) (m : Nat)
    (y : Word K) : HeaderOK (append (pack R d x m) y) R :=
  ⟨(pack_header R d x m y (head_long R)).trans (header_zero R d),
   fun _ hi => (pack_header R d x m y (Nat.lt_of_lt_of_le hi
     (Nat.le_trans (Nat.le_succ _) (head_long R)))).trans (header_one d hi)⟩

theorem pack_gap_ok (R : Nat) (d : Index.Description) (x : Word n) {m : Nat}
    (y : Word K) (hm : 0 < m) : GapOK (append (pack R d x m) y) R n := by
  have fields := pack_fields R d x m y (Nat.lt_add_of_pos_right hm)
  have sym : symbol x n = hole := dite_eq_right (Nat.lt_irrefl n)
  rw [sym] at fields
  exact ⟨fields.2,fun _ hi => (pack_fixed R d x m y hi).2⟩

theorem pack_data (R : Nat) (d : Index.Description) (x : Word n) (m : Nat) (y : Word K) :
    ProgramAt (data (append (pack R d x m) y) (packLength R n m) R) R d ∧
    SourceAt (data (append (pack R d x m) y) (packLength R n m) R) x :=
  ⟨fun _ _ _ _ _ _ ht hq ha hu hb hw =>
    (pack_header R d x m y (spot_lt ht hq ha hu hb hw)).trans
      (header_at d ht hq ha hu hb hw),
   fun _ hi => (pack_fixed R d x m y hi).1⟩

theorem written_tile (R L : Nat) (p : Word L) (T : Table) :
    Written (data (append p (tile L T)) L R) L T :=
  fun _ _ _ _ _ _ ht hq ha hu hb hw =>
    (stream_right p (tile L T) (place_lt ht hq ha hu hb hw)).trans
      (tile_at L T ht hq ha hu hb hw)

theorem pack_shape (R : Nat) (d : Index.Description) (x : Word n) (m : Nat)
    (y : Word (certSize (packLength R n m))) (hr : 2 ≤ R) (hm : 0 < m) :
    Shape (append (pack R d x m) y) (packLength R n m) R n :=
  ⟨rfl,hr,radius_bound _ _ _,source_bound _ _ _,
    pack_header_ok R d x m y,pack_gap_ok R d x y hm⟩


end PNP.Pure.Tape.Universal

#print axioms PNP.Pure.Tape.Universal.pack_header
#print axioms PNP.Pure.Tape.Universal.pack_payload
#print axioms PNP.Pure.Tape.Universal.pack_fields
#print axioms PNP.Pure.Tape.Universal.pack_fixed
#print axioms PNP.Pure.Tape.Universal.pack_header_ok
#print axioms PNP.Pure.Tape.Universal.pack_gap_ok
#print axioms PNP.Pure.Tape.Universal.pack_data
#print axioms PNP.Pure.Tape.Universal.written_tile
#print axioms PNP.Pure.Tape.Universal.pack_shape
