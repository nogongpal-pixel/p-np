import PNP.PureExPadReset
import PNP.PureExPadCost

/-!
# A doubling and the two cases of an input visit

A completed group changes a suffix of length w into a suffix of length
w+w. An incomplete group leaves the suffix unchanged. The same price is
used for every visit within a given run.
-/

namespace PNP.Pure.Tape.Pad.ExPad

open PNP.Pure.Tape.Pad.Prefix

variable {Q Γ : Type} {d n : Nat}
variable (M : Machine Q Γ) (mark : Option Bool → Γ) (hd : 0 < d) (x : Word n)
variable (i w m : Nat)

theorem copies (room : n+w+w ≤ m) :
    ∀ j, j ≤ w →
      Walk (wrapper M mark hd) .duplicate 0 (layout M mark x (n+w) i n (n+w))
        .duplicate 0 (layout M mark x (n+w) i (n+j) (n+w+j)) (price m * j)
  | 0, _ => Walk.same _ _ _ _
  | j+1, hj =>
    have prev := Nat.le_of_succ_le hj
    have old := Nat.add_lt_add_left hj n
    have src := Nat.le_trans (Nat.le_of_lt old) (Nat.le_trans (Nat.le_add_right _ _) room)
    have dst := Nat.le_trans (Nat.add_le_add_left prev (n+w)) room
    have visit := (mark_one M mark hd x (n+w) i (n+j) (n+w+j) old).follow
      (write_one M mark hd x (n+w) i (n+(j+1)) (n+w+j))
    (copies room j prev).follow (visit.weaken (pair_cost src dst))

theorem duplicate (room : n+w+w ≤ m) :
    Walk (wrapper M mark hd) .duplicate 0 (layout M mark x (n+w) i n (n+w))
      (.inspect (beginIndex hd)) 0 (layout M mark x (n+w+w) i n (n+w+w))
      (price m * w + closeTime (n+w+w)) :=
  (copies M mark hd x i w m room w (Nat.le_refl _)).follow
    (close_copy M mark hd x (n+w) i (n+w+w) (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))

theorem read_short (r : Fin d) (more : r.val+1 < d) (hi : i < n) (room : n+w ≤ m) :
    Walk (wrapper M mark hd) (.inspect r) 0 (layout M mark x (n+w) i n (n+w))
      (.inspect ⟨r.val+1,more⟩) 0 (layout M mark x (n+w) (i+1) n (n+w)) (price m) := by
  have next := read_one M mark hd x (n+w) i r hi
  have eq : bump r = .inspect ⟨r.val+1,more⟩ := dite_eq_left more
  rw [eq] at next
  exact next.weaken (single_cost (Nat.le_trans (Nat.le_of_lt (Nat.lt_add_right w hi)) room))

theorem read_full (r : Fin d) (full : r.val+1 = d) (hi : i < n) (room : n+w+w ≤ m) :
    Walk (wrapper M mark hd) (.inspect r) 0 (layout M mark x (n+w) i n (n+w))
      (.inspect (beginIndex hd)) 0 (layout M mark x (n+w+w) (i+1) n (n+w+w))
      (price m * (w+1)) := by
  have next := read_one M mark hd x (n+w) i r hi
  have eq : bump r = .duplicate := dite_eq_right (fun h => Nat.ne_of_lt h full)
  rw [eq] at next
  have bound := Nat.le_trans (Nat.le_of_lt (Nat.lt_add_right w (Nat.lt_add_right w hi))) room
  exact (next.follow (duplicate M mark hd x (i+1) w m room)).weaken (double_cost bound room)

end PNP.Pure.Tape.Pad.ExPad

#print axioms PNP.Pure.Tape.Pad.ExPad.copies
#print axioms PNP.Pure.Tape.Pad.ExPad.duplicate
#print axioms PNP.Pure.Tape.Pad.ExPad.read_short
#print axioms PNP.Pure.Tape.Pad.ExPad.read_full
