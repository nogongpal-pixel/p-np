import PNP.PureHead

/-!
# A finite set of marker bits per tape cell

The recursive product has one coordinate for each list entry. Reading
uses the first occurrence of a key and marking updates every occurrence.
No uniqueness premise on the key list or equality of functions is needed.
-/

namespace PNP.Pure.Tape.Heads

variable {I : Type}

def Flags : List I → Type
  | [] => Unit
  | _ :: tail => Bool × Flags tail

def flagsEq : ∀ l : List I, DecidableEq (Flags l)
  | [] => inferInstanceAs (DecidableEq Unit)
  | _ :: tail =>
    letI : DecidableEq (Flags tail) := flagsEq tail
    inferInstanceAs (DecidableEq (Bool × Flags tail))

def bits := [false,true]

theorem all_bits (b : Bool) : b ∈ bits :=
  match b with
  | false => .head _
  | true => .tail _ (.head _)

def flags : (l : List I) → List (Flags l)
  | [] => [()]
  | _ :: tail => cross Prod.mk (flags tail) bits

theorem all_flags : ∀ (l : List I) (u : Flags l), u ∈ flags l
  | [], () => .head _
  | _ :: tail, u =>
    let v : Bool × Flags tail := u
    cross_has Prod.mk (all_bits v.1) (all_flags tail v.2)

def uniform (b : Bool) : (l : List I) → Flags l
  | [] => ()
  | _ :: tail => (b, uniform b tail)

variable (eq : DecidableEq I)

def read (i : I) : (l : List I) → Flags l → Bool
  | [], _ => false
  | j :: tail, u =>
    let v : Bool × Flags tail := u
    @ite Bool (i = j) (eq i j) v.1 (read i tail v.2)

def mark (i : I) (b : Bool) : (l : List I) → Flags l → Flags l
  | [], _ => ()
  | j :: tail, u =>
    let v : Bool × Flags tail := u
    (@ite Bool (i = j) (eq i j) b v.1,mark i b tail v.2)

variable {i j : I} {l : List I}

theorem read_head (h : i = j) (u : Flags (j :: l)) :
    read eq i (j :: l) u = (u : Bool × Flags l).1 :=
  @ite_eq_left (i = j) (eq i j) h _ _ _

theorem read_tail (h : i ≠ j) (u : Flags (j :: l)) :
    read eq i (j :: l) u = read eq i l (u : Bool × Flags l).2 :=
  @ite_eq_right (i = j) (eq i j) h _ _ _

theorem mark_head (h : i = j) (b : Bool) (u : Flags (j :: l)) :
    (mark eq i b (j :: l) u : Bool × Flags l).1 = b :=
  @ite_eq_left (i = j) (eq i j) h _ _ _

theorem mark_skip (h : i ≠ j) (b : Bool) (u : Flags (j :: l)) :
    (mark eq i b (j :: l) u : Bool × Flags l).1 = (u : Bool × Flags l).1 :=
  @ite_eq_right (i = j) (eq i j) h _ _ _

theorem read_uniform (b : Bool) (h : i ∈ l) : read eq i l (uniform b l) = b :=
  List.Mem.rec (motive := fun t _ => read eq i t (uniform b t) = b)
    (fun _ => read_head eq rfl _) (fun k {_} _ ih =>
      letI := eq
      if H : i = k then read_head eq H _ else (read_tail eq H _).trans ih) h

theorem read_mark (b : Bool) (h : i ∈ l) :
    ∀ u : Flags l, read eq i l (mark eq i b l u) = b :=
  List.Mem.rec
    (motive := fun t _ => ∀ u : Flags t, read eq i t (mark eq i b t u) = b)
    (fun _ u => (read_head eq rfl _).trans (mark_head eq rfl b u))
    (fun k {_} _ ih u =>
      letI := eq
      if H : i = k then (read_head eq H _).trans (mark_head eq H b u)
      else (read_tail eq H _).trans (ih _)) h

theorem read_other (h : j ≠ i) (b : Bool) :
    ∀ (t : List I) (u : Flags t), read eq j t (mark eq i b t u) = read eq j t u
  | [], _ => rfl
  | k :: tail, u =>
    letI := eq
    if H : j = k then
      have diff : i ≠ k := fun same => h (H.trans same.symm)
      (read_head eq H _).trans ((mark_skip eq diff b u).trans (read_head eq H u).symm)
    else
      let v : Bool × Flags tail := u
      (read_tail eq H _).trans ((read_other h b tail v.2).trans (read_tail eq H u).symm)

end PNP.Pure.Tape.Heads

#print axioms PNP.Pure.Tape.Heads.all_bits
#print axioms PNP.Pure.Tape.Heads.all_flags
#print axioms PNP.Pure.Tape.Heads.read_head
#print axioms PNP.Pure.Tape.Heads.read_tail
#print axioms PNP.Pure.Tape.Heads.mark_head
#print axioms PNP.Pure.Tape.Heads.mark_skip
#print axioms PNP.Pure.Tape.Heads.read_uniform
#print axioms PNP.Pure.Tape.Heads.read_mark
#print axioms PNP.Pure.Tape.Heads.read_other
