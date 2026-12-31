import PNP.PureHeaderTile
import PNP.PureHeaderPrefix

/-!
# A fixed prefix containing the verifier tables

A run of R ones and its terminating zero precede the six tables. The
description may be arbitrary. Correct readout of a table bit alone
imposes no legality or time bound on the described machine.
-/

namespace PNP.Pure.Tape.Universal

open PNP.Pure.Tape.Lift

def unary (R : Nat) : Word (R+1) := fun j => decide (j.val < R)

def headerWord (R : Nat) (d : Index.Description) : Word (headSize R) :=
  append (unary R) (tile R (content d))

variable {R t q a u b w i : Nat}

theorem spot_lt (ht : t < 6) (hq : q ≤ R) (ha : a ≤ R) (hu : u ≤ R)
    (hb : b ≤ R) (hw : w ≤ R) : spot R t q a u b w < headSize R :=
  Nat.add_lt_add_left (place_lt ht hq ha hu hb hw) _

theorem header_one (d : Index.Description) (hi : i < R) :
    stream (headerWord R d) i = true :=
  have inside := Nat.lt_succ_of_lt hi
  (stream_left (unary R) (tile R (content d)) inside).trans
    ((in_word (unary R) inside).trans ((truth _).mpr hi))

theorem header_zero (R : Nat) (d : Index.Description) :
    stream (headerWord R d) R = false :=
  have inside := Nat.lt_succ_self R
  (stream_left (unary R) (tile R (content d)) inside).trans
    ((in_word (unary R) inside).trans (Bool.eq_false_iff.mpr
      fun h => Nat.lt_irrefl R ((truth _).mp h)))

theorem header_at (d : Index.Description) (ht : t < 6) (hq : q ≤ R) (ha : a ≤ R)
    (hu : u ≤ R) (hb : b ≤ R) (hw : w ≤ R) :
    stream (headerWord R d) (spot R t q a u b w) = content d t q a u b w :=
  (stream_right (unary R) (tile R (content d)) (place_lt ht hq ha hu hb hw)).trans
    (tile_at R (content d) ht hq ha hu hb hw)

theorem header (R : Nat) (d : Index.Description) :
    ∃ pre : Word (headSize R),
      (∀ i, i < R → stream pre i = true) ∧
      stream pre R = false ∧
      ∀ t q a u b w, t < 6 → q ≤ R → a ≤ R → u ≤ R → b ≤ R → w ≤ R →
        stream pre (spot R t q a u b w) = content d t q a u b w :=
  ⟨headerWord R d,fun _ => header_one d,header_zero R d,
    fun _ _ _ _ _ _ => header_at d⟩


end PNP.Pure.Tape.Universal

#print axioms PNP.Pure.Tape.Universal.spot_lt
#print axioms PNP.Pure.Tape.Universal.header_one
#print axioms PNP.Pure.Tape.Universal.header_zero
#print axioms PNP.Pure.Tape.Universal.header_at
#print axioms PNP.Pure.Tape.Universal.header
