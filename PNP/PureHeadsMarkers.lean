import PNP.PureHeadsMachine
import PNP.PureJourney

/-!
# Tape invariant for the bounded positions

The origin and the input track are immutable after initialization.
For each key there is exactly one marked position. Changing the bit
for one key preserves every other key, even at coincident positions.
-/

namespace PNP.Pure.Tape.Heads

variable {I Q : Type} {n : Nat} {x : Word n} {s : Scene I Q}

def spot (p d : Nat) : Bool := if d = p then true else false

theorem negative {b : Bool} (h : b = false) : b ≠ true :=
  fun yes => Bool.false_ne_true (h.symm.trans yes)

theorem shift_le {a : Nat} (h : a ≤ n) : ∀ d, shift n a d ≤ n
  | .left => Nat.le_trans (Nat.pred_le a) h
  | .stay => h
  | .right =>
    if lt : a < n then Nat.le_trans (Nat.le_of_eq (ite_eq_left lt)) lt
    else Nat.le_trans (Nat.le_of_eq (ite_eq_right lt)) h

theorem landed (x : Word n) (p : Nat) :
    ∀ d, advance p (turn (look x p) d) = shift n p d
  | .left => rfl
  | .stay => rfl
  | .right =>
    if h : p < n then
      have read : look x p = some (x ⟨p,h⟩) := dite_eq_left h
      have dir : turn (look x p) .right = .right := ite_eq_left (congrArg Option.isSome read)
      (congrArg (advance p) dir).trans (ite_eq_left h).symm
    else
      have read : look x p = none := dite_eq_right h
      have dir : turn (look x p) .right = .stay :=
        ite_eq_right (negative (congrArg Option.isSome read))
      (congrArg (advance p) dir).trans (ite_eq_right h).symm

variable (C : Control I Q)

structure Layout (x : Word n) (s : Scene I Q) (a : Nat → Cell C) : Prop where
  inside : ∀ i, s.pos i ≤ n
  boundary : ∀ d, (a d).1 = (d == 0)
  input : ∀ d, (a d).2.1 = look x d
  positions : ∀ i d, found C i (a d) = spot (s.pos i) d

def change (a : Nat → Cell C) (i : I) (p : Nat) (b : Bool) : Nat → Cell C :=
  Tape.put a p (paint C i b (a p))

def relocate (a : Nat → Cell C) (i : I) (p d : Nat) : Nat → Cell C :=
  change C (change C a i p false) i d true

def visible (v : Cell C) : Bool × Option Bool := (v.1,v.2.1)

theorem change_visible (a : Nat → Cell C) (i : I) (p : Nat) (b : Bool) (d : Nat) :
    visible C (change C a i p b d) = visible C (a d) :=
  if hit : d = p then
    (congrArg (visible C) (show change C a i p b d = paint C i b (a p)
      from ite_eq_left hit)).trans (congrArg (fun j => visible C (a j)) hit.symm)
  else congrArg (visible C) (Tape.put_away a _ hit)

theorem change_here (a : Nat → Cell C) (i : I) (p : Nat) (b : Bool) :
    found C i (change C a i p b p) = b :=
  (congrArg (found C i) (Tape.put_here a p (paint C i b (a p)))).trans
    (read_mark C.keyEq b (C.covers i) (a p).2.2)

theorem change_other (a : Nat → Cell C) {i j : I} (h : j ≠ i)
    (p : Nat) (b : Bool) (d : Nat) :
    found C j (change C a i p b d) = found C j (a d) :=
  if hit : d = p then
    (congrArg (found C j) (show change C a i p b d = paint C i b (a p)
      from ite_eq_left hit)).trans
      ((read_other C.keyEq h b C.keys (a p).2.2).trans
        (congrArg (fun k => found C j (a k)) hit.symm))
  else congrArg (found C j) (Tape.put_away a _ hit)

variable {C : Control I Q} {a : Nat → Cell C}

theorem Layout.erased (h : Layout C x s a) (i : I) (d : Nat) :
    found C i (change C a i (s.pos i) false d) = false :=
  if hit : d = s.pos i then
    (congrArg (fun k => found C i (change C a i (s.pos i) false k)) hit).trans
      (change_here C a i _ false)
  else
    (congrArg (found C i) (Tape.put_away a _ hit)).trans
      ((h.positions i d).trans (ite_eq_right hit))

theorem Layout.placed (h : Layout C x s a) (i : I) (p d : Nat) :
    found C i (relocate C a i (s.pos i) p d) = spot p d :=
  let z := change C a i (s.pos i) false
  if hit : d = p then
    (congrArg (fun k => found C i (change C z i p true k)) hit).trans
      ((change_here C z i p true).trans (ite_eq_left hit).symm)
  else
    (congrArg (found C i) (Tape.put_away z _ hit)).trans
      ((h.erased i d).trans (ite_eq_right hit).symm)

theorem Layout.move (h : Layout C x s a) (i : I) (p : Nat) (q : Q) (ok : p ≤ n) :
    Layout C x ⟨q,put C s.pos i p⟩ (relocate C a i (s.pos i) p) :=
  letI := C.keyEq
  let z := change C a i (s.pos i) false
  let y := relocate C a i (s.pos i) p
  have old := fun d =>
    (change_visible C z i p true d).trans (change_visible C a i (s.pos i) false d)
  ⟨fun j =>
    if e : j = i then Nat.le_trans (Nat.le_of_eq (ite_eq_left e)) ok
    else Nat.le_trans (Nat.le_of_eq (ite_eq_right e)) (h.inside j),
   fun d => (congrArg Prod.fst (old d)).trans (h.boundary d),
   fun d => (congrArg Prod.snd (old d)).trans (h.input d),
   fun j d =>
    if e : j = i then
      have dest : put C s.pos i p j = p := ite_eq_left e
      (congrArg (fun key => found C key (y d)) e).trans
        ((h.placed i p d).trans (congrArg (fun k => spot k d) dest.symm))
    else
      have dest : put C s.pos i p j = s.pos j := ite_eq_right e
      (change_other C z e p true d).trans
        ((change_other C a e (s.pos i) false d).trans
          ((h.positions j d).trans (congrArg (fun k => spot k d) dest.symm)))⟩

end PNP.Pure.Tape.Heads

#print axioms PNP.Pure.Tape.Heads.Layout.inside
#print axioms PNP.Pure.Tape.Heads.Layout.boundary
#print axioms PNP.Pure.Tape.Heads.Layout.input
#print axioms PNP.Pure.Tape.Heads.Layout.positions
#print axioms PNP.Pure.Tape.Heads.negative
#print axioms PNP.Pure.Tape.Heads.shift_le
#print axioms PNP.Pure.Tape.Heads.landed
#print axioms PNP.Pure.Tape.Heads.change_visible
#print axioms PNP.Pure.Tape.Heads.change_here
#print axioms PNP.Pure.Tape.Heads.change_other
#print axioms PNP.Pure.Tape.Heads.Layout.erased
#print axioms PNP.Pure.Tape.Heads.Layout.placed
#print axioms PNP.Pure.Tape.Heads.Layout.move
