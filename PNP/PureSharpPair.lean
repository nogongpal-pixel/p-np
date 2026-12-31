import PNP.PureSharpSingle

/-!
# A square identity matrix in each positive record

The request for the head at time 2i+1 compares the column with i.
Separate variables for time and column expose both sets of low pins.
-/

namespace PNP.Pure.Tape.TraceBound.Sharp.Scan

open Universal

variable {n R r i j h : Nat} {p : Program (Pin n)} {x : Word n}

def Square (p : Program (Pin n)) (r : Nat) :=
  ∀ i h, i < 2^r → h ≤ 2^n →
    (decode p 2 (push i true) h 0 0 0 = true ↔ h = i)

theorem square (size : TableauProof.Fits machine (2^n) R n)
    (start : Starts (code machine R) x) (valid : Evidence x R (decode p))
    (late : (n+n)*2+1 ≤ 2^n) (room : 2^r ≤ n+n) : Square p r := by
  intro i h low enough
  have within := Nat.lt_of_lt_of_le low room
  have early := Nat.mul_le_mul_right 2 within
  rw [Nat.succ_mul] at early
  exact probe_exact size start valid within (Nat.le_trans (Nat.le_succ_of_le early) late) enough

def pair (n : Nat) (x y : Word r) := request n 2 (push (value x) true) (value y)

def solid (r : Nat) (b : Bool) : Word r := fun _ => b
def toggle (j : Fin r) (b : Bool) : Word r :=
  fun i => if i.val = j.val then !b else b

theorem changed_value (j : Fin r) (b : Bool) :
    value (solid r b) ≠ value (toggle j b) := by
  intro same
  have left := (dig_value (solid r b) _).trans (Lift.in_word _ j.isLt)
  have right := (dig_value (toggle j b) _).trans (Lift.in_word _ j.isLt)
  rw [same] at left
  have eq : b = !b := (left.symm.trans right).trans (ite_eq_left rfl)
  cases b with
  | false => exact Bool.false_ne_true eq
  | true => exact Bool.false_ne_true eq.symm

theorem unchanged_digit (j : Fin r) (b : Bool) (k : Nat) (ne : k ≠ j.val) :
    dig (value (solid r b)) k = dig (value (toggle j b)) k := by
  rw [dig_value,dig_value]
  if small : k < r then
    rw [Lift.in_word _ small,Lift.in_word _ small]
    exact (ite_eq_right ne).symm
  else
    unfold Lift.stream
    rw [dite_eq_right small,dite_eq_right small]

theorem unchanged_time (j : Fin r) (b : Bool) (k : Nat) (ne : k ≠ j.val+1) :
    dig (push (value (solid r b)) true) k = dig (push (value (toggle j b)) true) k := by
  cases k with
  | zero => rw [dig_push_zero,dig_push_zero]
  | succ k =>
    rw [dig_push_next,dig_push_next]
    exact unchanged_digit j b k (fun eq => ne (congrArg Nat.succ eq))

def tPin (width : r ≤ n) (j : Fin r) : Pin n :=
  (timeAxis,⟨j.val+1,Nat.succ_lt_succ (Nat.lt_of_lt_of_le j.isLt width)⟩)

def iPin (width : r ≤ n) (j : Fin r) : Pin n :=
  (indexAxis,⟨j.val,Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le j.isLt width)⟩)

def anchor (n r : Nat) (b : Bool) := pair n (solid r b) (solid r b)

theorem anchor_t (width : r ≤ n) (j : Fin r) (b : Bool) :
    anchor n r b (tPin width j) = b :=
  (dig_push_next _ _ _).trans ((dig_value (solid r b) _).trans (Lift.in_word _ j.isLt))

theorem anchor_i (width : r ≤ n) (j : Fin r) (b : Bool) :
    anchor n r b (iPin width j) = b :=
  (dig_value (solid r b) _).trans (Lift.in_word _ j.isLt)

theorem matrix (width : r ≤ n) (test : Square p r) (u v : Word r) :
    output p (pair n u v) = true ↔ value v = value u :=
  test _ _ (value_lt u) (Nat.le_trans (Nat.le_of_lt (value_lt v))
    (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) width))

theorem diagonal (width : r ≤ n) (test : Square p r) (b : Bool) :
    output p (anchor n r b) = true := (matrix width test _ _).mpr rfl

theorem time_hit (width : r ≤ n) (test : Square p r) (j : Fin r) (b : Bool) :
    SensitiveAt p (anchor n r b) (tPin width j) := by
  refine ⟨pair n (toggle j b) (solid r b),time_only (k := (tPin width j).2)
    2 _ (unchanged_time j b),?_⟩
  intro eq
  exact changed_value j b ((matrix width test (toggle j b) (solid r b)).mp
    (eq.symm.trans (diagonal width test b)))

theorem index_hit (width : r ≤ n) (test : Square p r) (j : Fin r) (b : Bool) :
    SensitiveAt p (anchor n r b) (iPin width j) := by
  refine ⟨pair n (solid r b) (toggle j b),column_only (k := (iPin width j).2)
    2 _ (unchanged_digit j b),?_⟩
  intro eq
  exact changed_value j b ((matrix width test (solid r b) (toggle j b)).mp
    (eq.symm.trans (diagonal width test b))).symm

theorem twin_count (width : r ≤ n) (test : Square p r) {l : List (Pin n)}
    (keep : ∀ i, Twin p (anchor n r false) (anchor n r true) i → i ∈ l) :
    r+r ≤ l.length := by
  refine two_lists (tPin width) (iPin width)
    (fun _ _ e => Fin.ext (Nat.succ.inj (congrArg (fun a => a.2.val) e)))
    (fun _ _ e => Fin.ext (congrArg (fun a => a.2.val) e))
    (fun _ _ e => (by decide : 1 ≠ 2) (congrArg (fun a => a.1.val) e)) ?_ ?_
  · intro j
    refine keep _ ⟨?_,time_hit width test j false,time_hit width test j true⟩
    rw [anchor_t,anchor_t]
    exact Bool.false_ne_true
  · intro j
    refine keep _ ⟨?_,index_hit width test j false,index_hit width test j true⟩
    rw [anchor_i,anchor_i]
    exact Bool.false_ne_true

theorem paid_support (width : r ≤ n) (pos : 0 < n)
    (h : Tests p) (test : Square p r) :
    (n+n+4) + (r+r) + p.negs ≤ p.size + 1 := by
  obtain ⟨a,budget,valid⟩ := two_anchor_bound p _ _
    ((diagonal width test false).trans (diagonal width test true).symm)
  exact Nat.le_trans (Nat.add_le_add_right
    (Nat.add_le_add (support h pos valid.1) (twin_count width test valid.2)) _) budget

end PNP.Pure.Tape.TraceBound.Sharp.Scan

#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.square
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.changed_value
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.unchanged_digit
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.unchanged_time
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.anchor_t
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.anchor_i
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.matrix
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.diagonal
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.time_hit
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.index_hit
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.twin_count
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.paid_support
