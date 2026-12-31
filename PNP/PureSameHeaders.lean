import PNP.PureSameLabels
import PNP.PureHierarchyPrefix
import PNP.PureSliceForce

/-!
# Program headers for opposite readouts

Changing only acceptance labels leaves all transition and halting
data unchanged. Because the diagonal word encodes the dual machine,
increasing the labels decreases the corresponding header pointwise.
-/

namespace PNP.Pure.Tape.DiagonalTime.Clash

open Universal

variable {Q Γ : Type} {n m R k : Nat} {a b : Q → Bool}

def relabeled (M : Machine Q Γ) (a : Q → Bool) : Machine Q Γ := { M with accept := a }

theorem snoc_sub {x y : Word n} {u v : Bool} (h : Sub x y) (last : u = true → v = true) :
    Sub (snoc x u) (snoc y v) := by
  intro i yes
  by_cases early : i.val < n
  · exact (dite_eq_left early).trans
      (h ⟨i.val, early⟩ ((snoc_start x u i.val early).symm.trans yes))
  · have read : snoc x u i = u := dite_eq_right early
    exact (dite_eq_right early).trans (last (read.symm.trans yes))

theorem append_sub {x y : Word n} {u v : Word m} (h : Sub x y) (g : Sub u v) :
    Sub (append x u) (append y v) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    have early : Sub (initWord u) (initWord v) :=
      fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    exact snoc_sub (ih early) (g (last m))

theorem answer_sub (le : Sub a b) (states : List Q) (q : Nat) :
    Index.readBit (Index.field (Index.table (fun s => bit (!b s)) states) q) = true →
    Index.readBit (Index.field (Index.table (fun s => bit (!a s)) states) q) = true := by
  induction states generalizing q with
  | nil => exact id
  | cons r rs ih =>
    cases q with
    | zero =>
      rw [Index.table, Index.table, Index.field_head, Index.field_head,
        Index.read_bit, Index.read_bit]
      exact fun neg => (Window.invert_iff _).mpr fun hit =>
        (Window.invert_iff _).mp neg (le r hit)
    | succ q =>
      rw [Index.table, Index.table, Index.field_next, Index.field_next]
      exact ih q

theorem content_sub (M : Machine Q Γ) (le : Sub a b) (t q i u j w : Nat) :
    content (Index.describe (dual (relabeled M b))) t q i u j w = true →
    content (Index.describe (dual (relabeled M a))) t q i u j w = true := by
  match t with
  | 0 | 1 | 2 | 3 => exact id
  | 4 => exact answer_sub le M.states q
  | _+5 => exact id

theorem code_sub (M : Machine Q Γ) (le : Sub a b) (R : Nat) :
    Sub (Code (relabeled M b) R) (Code (relabeled M a) R) :=
  append_sub (fun _ h => h) (fun _ => content_sub M le _ _ _ _ _ _)

theorem code_prefix (M N : Machine Q Γ) (bound : k < R) (w : Word m) :
    Slice.Prefix k (append (Code M R) w) (append (Code N R) w) := by
  have room := Nat.le_trans (Nat.le_succ R) (head_long R)
  have size := Nat.lt_of_lt_of_le bound (Nat.le_trans room (Nat.le_add_right _ m))
  refine ⟨size, size, ?_⟩
  intro i low
  have digit := Nat.lt_of_le_of_lt low bound
  have early := Nat.lt_of_lt_of_le digit room
  exact ((Lift.stream_left (Code M R) w early).trans (header_one _ digit)).trans
    ((Lift.stream_left (Code N R) w early).trans (header_one _ digit)).symm

end PNP.Pure.Tape.DiagonalTime.Clash

#print axioms PNP.Pure.Tape.DiagonalTime.Clash.snoc_sub
#print axioms PNP.Pure.Tape.DiagonalTime.Clash.append_sub
#print axioms PNP.Pure.Tape.DiagonalTime.Clash.answer_sub
#print axioms PNP.Pure.Tape.DiagonalTime.Clash.content_sub
#print axioms PNP.Pure.Tape.DiagonalTime.Clash.code_sub
#print axioms PNP.Pure.Tape.DiagonalTime.Clash.code_prefix
