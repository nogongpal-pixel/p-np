import PNP.PureLengthData

/-!
# Placing words at given offsets

A block records a length bound and pointwise agreement. The initial
payload is the unmodified input followed by the old certificate.
The rest of the new certificate starts with the two tables.
-/

namespace PNP.Pure.Tape.LengthCode

open Universal TraceBound Lift

variable {N n m a L R h : Nat} {y : Word N} {w : Word m}

def Block (y : Word N) (a : Nat) (w : Word m) :=
  a+m ≤ N ∧ ∀ i, i < m → stream y (a+i) = stream w i

theorem start_block (w : Word m) (y : Word N) : Block (append w y) 0 w := by
  constructor
  · exact Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) (Nat.le_add_right _ _)
  · intro i lt
    rw [Nat.zero_add]
    exact stream_left w y lt

theorem block_at_zero (b : Block y 0 w) {i : Nat} (lt : i < m) :
    stream y i = stream w i :=
  (congrArg (stream y) (Nat.zero_add i).symm).trans (b.2 i lt)

theorem cut (y : Word N) (le : m ≤ N) : ∃ w : Word m, Block y 0 w := by
  let w : Word m := fun i => stream y i.val
  refine ⟨w, Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) le, ?_⟩
  intro i lt
  rw [Nat.zero_add]
  exact (in_word w lt).symm

theorem Block.prepend (b : Block y a w) (x : Word n) : Block (append x y) (n+a) w := by
  constructor
  · rw [Nat.add_assoc]
    exact Nat.add_le_add_left b.1 _
  · intro i lt
    rw [Nat.add_assoc]
    have inside := Nat.lt_of_lt_of_le (Nat.add_lt_add_left lt a) b.1
    exact (stream_right x y inside).trans (b.2 i lt)

theorem source (x : Word n) (b : Block y 0 w) (L R h : Nat) :
    SourceAt (record (append x y) (n+m) L R h) (append x w) := by
  intro i le
  cases Nat.lt_or_ge i n with
  | inl left => exact (stream_left x y left).trans (stream_left x w left).symm
  | inr right =>
    obtain ⟨j, rfl⟩ := difference right
    have low := Nat.lt_of_add_lt_add_left le
    have inside := Nat.lt_of_lt_of_le low (Nat.le_trans (Nat.le_of_eq (Nat.zero_add _).symm) b.1)
    exact (stream_right x y inside).trans
      ((block_at_zero b low).trans (stream_right x w low).symm)

theorem copy_table {t : Table} (x : Word n) (b : Block y m (tile L t)) (R h : Nat) :
    Written (record (append x y) (n+m) L R h) L t := by
  intro i q a u v r hi hq ha hu hv hr
  have inside := place_lt hi hq ha hu hv hr
  exact ((b.prepend x).2 _ inside).trans (tile_at L t hi hq ha hu hv hr)

theorem copy_sheet (x : Word n) (b : Block y (m+certSize L) (Binary.sheet L)) :
    Binary.Good (append x y) (base (n+m) L) L := by
  have placed := b.prepend x
  unfold base
  rw [Nat.add_assoc n m]
  exact Binary.good_of_sheet placed.2

theorem fill (w : Word m) (L : Nat) (t : Table) (le : m + reserved L ≤ N) :
    ∃ y : Word N, Block y 0 w ∧ Block y m (tile L t) ∧
      Block y (m+certSize L) (Binary.sheet L) := by
  obtain ⟨r, rfl⟩ := Nat.le.dest le
  unfold reserved
  rw [Nat.add_assoc m, Nat.add_assoc (certSize L)]
  let rest := append (Binary.sheet L) (fun _ : Fin r => false)
  let table := append (tile L t) rest
  have sheet := (start_block (Binary.sheet L) (fun _ : Fin r => false)).prepend (tile L t)
  exact ⟨append w table, start_block w table, (start_block (tile L t) rest).prepend w,
    sheet.prepend w⟩

end PNP.Pure.Tape.LengthCode

#print axioms PNP.Pure.Tape.LengthCode.start_block
#print axioms PNP.Pure.Tape.LengthCode.block_at_zero
#print axioms PNP.Pure.Tape.LengthCode.cut
#print axioms PNP.Pure.Tape.LengthCode.Block.prepend
#print axioms PNP.Pure.Tape.LengthCode.source
#print axioms PNP.Pure.Tape.LengthCode.copy_table
#print axioms PNP.Pure.Tape.LengthCode.copy_sheet
#print axioms PNP.Pure.Tape.LengthCode.fill
