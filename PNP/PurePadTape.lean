import PNP.PurePadTable

/-!
# Pointwise contents of the preparation tracks

The bound a is the length of the original marked prefix. During
multiplication, i input positions and j positions in the current
copy of that prefix have been consumed. Exactly w output positions
have received their marked symbol.
-/

namespace PNP.Pure.Tape.Pad.Prefix

variable {Q Γ : Type} {a n d k : Nat}

def flag (k d : Nat) : Bool := if d < k then true else false

def first (d : Nat) : Bool := if d = 0 then true else false

def initial (single : Bool) (a : Nat) : Nat := if single then a else 0

def target (single : Bool) (n a : Nat) : Nat := if single then a+1 else n*a

theorem on (h : d < k) : flag k d = true := ite_eq_left h

theorem off (h : k ≤ d) : flag k d = false := ite_eq_right (Nat.not_lt_of_ge h)

theorem later (h : d ≠ 0) : first d = false := ite_eq_right h

theorem elsewhere (h : d ≠ k) : flag k d = flag (k+1) d :=
  (Nat.lt_or_ge d k).elim
    (fun lt => (on lt).trans (on (Nat.lt_succ_of_lt lt)).symm)
    (fun ge => (off ge).trans
      (off ((Nat.lt_or_eq_of_le ge).elim id (fun eq => False.elim (h eq.symm)))).symm)

theorem initial_in (single : Bool) (h : d < a) : flag (initial single a) d = single :=
  match single with
  | true => on h
  | false => off (Nat.zero_le _)

theorem initial_out (single : Bool) (h : a ≤ d) : flag (initial single a) d = false :=
  match single with
  | true => off h
  | false => off (Nat.zero_le _)

variable (M : Machine Q Γ) (mark : Option Bool → Γ)

def cell (r : Option Bool) (start bound outer inner used : Bool) : Symbol Γ :=
  ⟨start,r,bound,outer,inner,used,if used then mark r else plain M r⟩

def layout (x : Word n) (a i j w d : Nat) : Symbol Γ :=
  cell M mark (letter x d) (first d) (flag a d) (flag i d) (flag j d) (flag w d)

def before (x : Word n) (a w d : Nat) : Symbol Γ :=
  cell M mark (letter x d) false (flag a d) false false (flag w d)

theorem plain_input (single : Bool) (r : Option Bool) :
    plain (machine M mark single) r = fresh M r :=
  match r with
  | none => rfl
  | some _ => rfl

theorem initial_cell (single : Bool) (x : Word n) (a d : Nat) :
    row (machine M mark single) (tagged M mark single) x a d =
      before M mark x a (initial single a) d :=
  let r := letter x d
  let front := fun b w => cell M mark r false b false false w
  if h : d < a then
    (show row (machine M mark single) (tagged M mark single) x a d =
        tagged M mark single r from ite_eq_left h).trans
      (congr (congrArg front (on h)) (initial_in single h)).symm
  else
    have ge := Nat.le_of_not_lt h
    (show row (machine M mark single) (tagged M mark single) x a d =
        plain (machine M mark single) r from ite_eq_right h).trans
      ((plain_input M mark single r).trans
        (congr (congrArg front (off ge)) (initial_out single ge)).symm)

variable (x : Word n) (a i j w : Nat)

theorem payload (d : Nat) :
    (layout M mark x a i j w d).value = row M mark x w d :=
  let token := fun b : Bool => if b then mark (letter x d) else plain M (letter x d)
  if h : d < w then (congrArg token (on h)).trans (ite_eq_left h).symm
  else (congrArg token (off (Nat.le_of_not_lt h))).trans (ite_eq_right h).symm

theorem start_away (d : Nat) (h : d ≠ 0) :
    before M mark x a w d = layout M mark x a 0 0 w d :=
  let build := fun h i j => cell M mark (letter x d) h (flag a d) i j (flag w d)
  have z := off (Nat.zero_le d)
  (congr (congr (congrArg build (later h)) z) z).symm

theorem outer_at :
    {layout M mark x a i j w i with outer := true} = layout M mark x a (i+1) j w i :=
  (congrArg (fun b => cell M mark (letter x i) (first i) (flag a i) b (flag j i) (flag w i))
    (on (Nat.lt_succ_self i))).symm

theorem outer_away (d : Nat) (h : d ≠ i) :
    layout M mark x a i j w d = layout M mark x a (i+1) j w d :=
  congrArg (fun b => cell M mark (letter x d) (first d) (flag a d) b (flag j d) (flag w d))
    (elsewhere h)

theorem inner_at :
    {layout M mark x a i j w j with inner := true} = layout M mark x a i (j+1) w j :=
  (congrArg (fun b => cell M mark (letter x j) (first j) (flag a j) (flag i j) b (flag w j))
    (on (Nat.lt_succ_self j))).symm

theorem inner_away (d : Nat) (h : d ≠ j) :
    layout M mark x a i j w d = layout M mark x a i (j+1) w d :=
  congrArg (fun b => cell M mark (letter x d) (first d) (flag a d) (flag i d) b (flag w d))
    (elsewhere h)

theorem erase_at :
    {layout M mark x a i (j+1) w j with inner := false} = layout M mark x a i j w j :=
  (congrArg (fun b => cell M mark (letter x j) (first j) (flag a j) (flag i j) b (flag w j))
    (off (Nat.le_refl j))).symm

theorem write_at :
    write mark (layout M mark x a i j w w) = layout M mark x a i j (w+1) w :=
  (congrArg (cell M mark (letter x w) (first w) (flag a w) (flag i w) (flag j w))
    (on (Nat.lt_succ_self w))).symm

theorem write_away (d : Nat) (h : d ≠ w) :
    layout M mark x a i j w d = layout M mark x a i j (w+1) d :=
  congrArg (cell M mark (letter x d) (first d) (flag a d) (flag i d) (flag j d))
    (elsewhere h)

end PNP.Pure.Tape.Pad.Prefix

#print axioms PNP.Pure.Tape.Pad.Prefix.on
#print axioms PNP.Pure.Tape.Pad.Prefix.off
#print axioms PNP.Pure.Tape.Pad.Prefix.later
#print axioms PNP.Pure.Tape.Pad.Prefix.elsewhere
#print axioms PNP.Pure.Tape.Pad.Prefix.initial_in
#print axioms PNP.Pure.Tape.Pad.Prefix.initial_out
#print axioms PNP.Pure.Tape.Pad.Prefix.plain_input
#print axioms PNP.Pure.Tape.Pad.Prefix.initial_cell
#print axioms PNP.Pure.Tape.Pad.Prefix.payload
#print axioms PNP.Pure.Tape.Pad.Prefix.start_away
#print axioms PNP.Pure.Tape.Pad.Prefix.outer_at
#print axioms PNP.Pure.Tape.Pad.Prefix.outer_away
#print axioms PNP.Pure.Tape.Pad.Prefix.inner_at
#print axioms PNP.Pure.Tape.Pad.Prefix.inner_away
#print axioms PNP.Pure.Tape.Pad.Prefix.erase_at
#print axioms PNP.Pure.Tape.Pad.Prefix.write_at
#print axioms PNP.Pure.Tape.Pad.Prefix.write_away
