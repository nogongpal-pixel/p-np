import PNP.PurePadTape

/-!
# Single visits of the preparation head

Each ordinary visit scans one marked prefix, changes at most one
boundary cell, then returns to the origin. A separate backward pass
clears the inner prefix between successive outer visits.
-/

namespace PNP.Pure.Tape.Pad.Prefix

variable {Q Γ : Type} {n : Nat}

def tour (d : Nat) := d+1+(d+1)

def resetTime (d : Nat) := 1+2*d

def closeTime (d : Nat) := d+1+resetTime d

theorem negative {b : Bool} (h : b = false) : b ≠ true :=
  fun yes => Bool.false_ne_true (h.symm.trans yes)

theorem check_yes {A : Type} {x y z : A} {b c : Bool} (hb : b = false) (hc : c = true) :
    (if b then x else if c then y else z) = y :=
  (ite_eq_right (negative hb)).trans (ite_eq_left hc)

theorem check_no {A : Type} {x y z : A} {b c : Bool} (hb : b = false) (hc : c = false) :
    (if b then x else if c then y else z) = z :=
  (ite_eq_right (negative hb)).trans (ite_eq_right (negative hc))

variable (M : Machine Q Γ) (mark : Option Bool → Γ) (single : Bool)
variable (x : Word n) (a i j w : Nat)

theorem boot :
    Walk (machine M mark single) .boot 0 (before M mark x a w)
      (enter single) 0 (layout M mark x a 0 0 w) 1 :=
  Walk.write (d := .stay) rfl (start_away M mark x a w)

theorem home (dst : Target) (k : Nat) :
    Walk (machine M mark single) (.back dst) k (layout M mark x a i j w)
      (resume M dst) 0 (layout M mark x a i j w) (k+1) :=
  have rewind := Walk.left (machine M mark single) (.back dst) (layout M mark x a i j w) k
    (fun _ pos _ => ite_eq_right (negative (later (Nat.ne_of_gt pos))))
  rewind.follow (Walk.pass (d := .stay) rfl)

theorem grow :
    Walk (machine M mark single) .grow 0 (layout M mark x a i j w)
      (resume M (next single)) 0 (layout M mark x a i j (w+1)) (tour w) :=
  let z := layout M mark x a i j w w
  have scan := Walk.right (machine M mark single) .grow (layout M mark x a i j w) w
    (fun _ h => ite_eq_left (on h))
  have ruleEnd : rule M mark single .grow z =
      ⟨.back (next single), write mark z, .stay⟩ :=
    ite_eq_right (negative (off (Nat.le_refl w)))
  have edge : Walk (machine M mark single) .grow w (layout M mark x a i j w)
      (.back (next single)) w (layout M mark x a i j (w+1)) 1 :=
    Walk.write (d := .stay)
      (ruleEnd.trans (congrArg (fun v => Instruction.mk (State.back (next single)) v Move.stay)
        (write_at M mark x a i j w))) (write_away M mark x a i j w)
  (scan.follow edge).follow (home M mark single x a i j (w+1) (next single) w)

theorem choose (h : i < n) :
    Walk (machine M mark false) .outer 0 (layout M mark x a i 0 w)
      .inner 0 (layout M mark x a (i+1) 0 w) (tour i) :=
  let z := layout M mark x a i 0 w i
  have scan := Walk.right (machine M mark false) .outer (layout M mark x a i 0 w) i
    (fun _ less => ite_eq_left (on less))
  have existsBit : z.raw.isSome = true := congrArg Option.isSome (letter_in x h)
  have ruleEnd : rule M mark false .outer z =
      ⟨.back .visit, {z with outer := true}, .stay⟩ :=
    check_yes (off (Nat.le_refl i)) existsBit
  have edge : Walk (machine M mark false) .outer i (layout M mark x a i 0 w)
      (.back .visit) i (layout M mark x a (i+1) 0 w) 1 :=
    Walk.write (d := .stay)
      (ruleEnd.trans (congrArg (fun v => Instruction.mk (State.back .visit) v Move.stay)
        (outer_at M mark x a i 0 w))) (outer_away M mark x a i 0 w)
  (scan.follow edge).follow (home M mark false x a (i+1) 0 w .visit i)

theorem exit :
    Walk (machine M mark false) .outer 0 (layout M mark x a n 0 w)
      (.run M.start) 0 (layout M mark x a n 0 w) (tour n) :=
  let z := layout M mark x a n 0 w n
  have scan := Walk.right (machine M mark false) .outer (layout M mark x a n 0 w) n
    (fun _ less => ite_eq_left (on less))
  have endBit : z.raw.isSome = false := congrArg Option.isSome (letter_out x (Nat.le_refl n))
  have ruleEnd : rule M mark false .outer z = ⟨.back .launch, z, .stay⟩ :=
    check_no (off (Nat.le_refl n)) endBit
  (scan.follow (Walk.pass (d := .stay) ruleEnd)).follow
    (home M mark false x a n 0 w .launch n)

theorem visit (h : j < a) :
    Walk (machine M mark false) .inner 0 (layout M mark x a i j w)
      .grow 0 (layout M mark x a i (j+1) w) (tour j) :=
  let z := layout M mark x a i j w j
  have scan := Walk.right (machine M mark false) .inner (layout M mark x a i j w) j
    (fun _ less => ite_eq_left (on less))
  have ruleEnd : rule M mark false .inner z =
      ⟨.back .grow, {z with inner := true}, .stay⟩ :=
    check_yes (off (Nat.le_refl j)) (on h)
  have edge : Walk (machine M mark false) .inner j (layout M mark x a i j w)
      (.back .grow) j (layout M mark x a i (j+1) w) 1 :=
    Walk.write (d := .stay)
      (ruleEnd.trans (congrArg (fun v => Instruction.mk (State.back .grow) v Move.stay)
        (inner_at M mark x a i j w))) (inner_away M mark x a i j w)
  (scan.follow edge).follow (home M mark false x a i (j+1) w .grow j)

theorem reset :
    ∀ j, Walk (machine M mark false) .reset j (layout M mark x a i j w)
      .outer 0 (layout M mark x a i 0 w) (resetTime j)
  | 0 => Walk.pass (d := .stay) rfl
  | j+1 =>
    let z := layout M mark x a i (j+1) w (j+1)
    have move : rule M mark false .reset z = ⟨.erase,z,.left⟩ :=
      ite_eq_right (negative (later (Nat.ne_of_gt (Nat.zero_lt_succ j))))
    have start : Walk (machine M mark false) .reset (j+1) (layout M mark x a i (j+1) w)
        .erase j (layout M mark x a i (j+1) w) 1 :=
      Walk.pass (d := .left) move
    have erase : Walk (machine M mark false) .erase j (layout M mark x a i (j+1) w)
        .reset j (layout M mark x a i j w) 1 :=
      Walk.write (d := .stay)
        (congrArg (fun v => Instruction.mk State.reset v Move.stay) (erase_at M mark x a i j w))
        (fun d h => (inner_away M mark x a i j w d h).symm)
    ((start.follow erase).follow (reset j)).weaken
      (Nat.le_of_eq (Nat.add_comm (1+1) (resetTime j)))

theorem close :
    Walk (machine M mark false) .inner 0 (layout M mark x a i a w)
      .outer 0 (layout M mark x a i 0 w) (closeTime a) :=
  let z := layout M mark x a i a w a
  have scan := Walk.right (machine M mark false) .inner (layout M mark x a i a w) a
    (fun _ less => ite_eq_left (on less))
  have ruleEnd : rule M mark false .inner z = ⟨.reset, z, .stay⟩ :=
    check_no (off (Nat.le_refl a)) (off (Nat.le_refl a))
  (scan.follow (Walk.pass (d := .stay) ruleEnd)).follow (reset M mark x a i w a)

end PNP.Pure.Tape.Pad.Prefix

#print axioms PNP.Pure.Tape.Pad.Prefix.negative
#print axioms PNP.Pure.Tape.Pad.Prefix.check_yes
#print axioms PNP.Pure.Tape.Pad.Prefix.check_no
#print axioms PNP.Pure.Tape.Pad.Prefix.boot
#print axioms PNP.Pure.Tape.Pad.Prefix.home
#print axioms PNP.Pure.Tape.Pad.Prefix.grow
#print axioms PNP.Pure.Tape.Pad.Prefix.choose
#print axioms PNP.Pure.Tape.Pad.Prefix.exit
#print axioms PNP.Pure.Tape.Pad.Prefix.visit
#print axioms PNP.Pure.Tape.Pad.Prefix.reset
#print axioms PNP.Pure.Tape.Pad.Prefix.close
