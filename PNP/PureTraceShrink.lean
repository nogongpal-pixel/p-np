import PNP.PureTraceBits

/-!
# Gate cost for saturating all six address fields

A single excess-bit disjunction per axis is shared by every retained
bit of that axis. The source circuit can be arbitrary.
-/

namespace PNP.Pure.Tape.TraceBound

variable {n r : Nat}

def allPins (r : Nat) : List (Pin r) :=
  cross Prod.mk (positions (r+1)) (positions 6)

theorem allPins_full (p : Pin r) : p ∈ allPins r :=
  cross_has _ (positions_all _ p.1) (positions_all _ p.2)

theorem allPins_len (r : Nat) : (allPins r).length = 6*(r+1) := by
  unfold allPins
  rw [cross_size,positions_length,positions_length]

def raw (n : Nat) (x : Input (Pin n)) := x

theorem high_run (r : Nat) (axis : Fin 6) (j : Fin (n+1)) :
    Run (raw n) (highBit r axis j) 0 := by
  if hi : r < j.val then
    obtain ⟨p,len,ok⟩ := Run.pin (k := 0) (raw n) (axis,j)
    exact ⟨p,len,fun x => (ok x).trans (ite_eq_left hi).symm⟩
  else
    obtain ⟨p,len,ok⟩ := Run.lit (k := 0) (raw n) false
    exact ⟨p,len,fun x => (ok x).trans (ite_eq_right hi).symm⟩

theorem overflow_run (r n : Nat) (axis : Fin 6) :
    Run (raw n) (overflow r axis) (n+1) := by
  have run := Run.any (positions (n+1)) (highBit r axis) (fun j _ => high_run r axis j)
  rw [positions_length,Nat.one_mul] at run
  exact run

def overhead (n r : Nat) := 6*(r+1) + (n+1)*6

theorem shrink_run (le : r ≤ n) (p : Program (Pin r)) :
    Run (raw n) (fun x => output p (shrink le x)) (p.size + overhead n r) := by
  have build := Run.list (positions 6) (overflow r) (fun ax _ => overflow_run r n ax)
    (t := p.size + 6*(r+1)) (u := fun x => output p (shrink le x))
  rw [positions_length] at build
  unfold overhead
  rw [← Nat.add_assoc]
  apply build
  intro V e keep supply
  have each : ∀ i : Pin r, Run e (fun x => shrink le x i) 1 := by
    intro i
    let j : Fin (n+1) := ⟨i.2.val,Nat.lt_of_lt_of_le i.2.isLt (Nat.succ_le_succ le)⟩
    exact Run.gate .either (keep (Run.pin (k := 0) (raw n) (i.1,j)))
      (supply _ (positions_all _ i.1))
  have rows := Run.list (allPins r) (fun i x => shrink le x i) (fun i _ => each i)
    (t := p.size) (u := fun x => output p (shrink le x))
    (fun _ _ available => Available.substitute p (fun i => available _ (allPins_full i)))
  rw [allPins_len,Nat.one_mul] at rows
  exact rows

variable {tag t i a b w : Nat}

def coord (tag t i a b w axis : Nat) :=
  if axis = 2 then i else field tag t a b w axis

theorem coord_clip (r axis : Nat) :
    clip r (coord tag t i a b w axis) =
      coord (clip r tag) (clip r t) (clip r i) (clip r a) (clip r b) (clip r w) axis := by
  match axis with
  | 0 | 1 | 2 | 3 | 4 | _+5 => rfl

theorem coord_le {L : Nat} (htag : tag ≤ L) (ht : t ≤ L) (hi : i ≤ L)
    (ha : a ≤ L) (hb : b ≤ L) (hw : w ≤ L) (axis : Nat) :
    coord tag t i a b w axis ≤ L := by
  match axis with
  | 0 => exact htag
  | 1 => exact ht
  | 2 => exact hi
  | 3 => exact ha
  | 4 => exact hb
  | _+5 => exact hw

theorem endpoint_le (n : Nat) : 2^n ≤ top (n+1) :=
  top_iff.mpr (by
    rw [Nat.pow_succ,Nat.mul_two]
    exact Nat.lt_add_of_pos_right (Nat.pow_pos (Nat.zero_lt_succ 1)))

theorem shrink_address (le : r ≤ n) (htag : tag ≤ top (r+1)) (ht : t ≤ 2^n)
    (hi : i ≤ 2^n) (ha : a ≤ 2^n) (hb : b ≤ 2^n) (hw : w ≤ 2^n) :
    Same (shrink le (address n tag t i a b w))
      (address r tag (clip (r+1) t) (clip (r+1) i) (clip (r+1) a)
        (clip (r+1) b) (clip (r+1) w)) := by
  intro p
  have large : tag ≤ top (n+1) := top_iff.mpr (Nat.lt_of_lt_of_le (top_iff.mp htag)
    (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) (Nat.succ_le_succ le)))
  have space := endpoint_le n
  have inside := coord_le large (Nat.le_trans ht space) (Nat.le_trans hi space)
    (Nat.le_trans ha space) (Nat.le_trans hb space) (Nat.le_trans hw space) p.1.val
  have sat := shrink_digit le p.1 p.2 (address n tag t i a b w) (fun _ => rfl) inside
  rw [coord_clip,clip_low htag] at sat
  exact sat

end PNP.Pure.Tape.TraceBound

#print axioms PNP.Pure.Tape.TraceBound.allPins_full
#print axioms PNP.Pure.Tape.TraceBound.allPins_len
#print axioms PNP.Pure.Tape.TraceBound.high_run
#print axioms PNP.Pure.Tape.TraceBound.overflow_run
#print axioms PNP.Pure.Tape.TraceBound.shrink_run
#print axioms PNP.Pure.Tape.TraceBound.coord_clip
#print axioms PNP.Pure.Tape.TraceBound.coord_le
#print axioms PNP.Pure.Tape.TraceBound.endpoint_le
#print axioms PNP.Pure.Tape.TraceBound.shrink_address
