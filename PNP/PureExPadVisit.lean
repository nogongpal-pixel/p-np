import PNP.PureExPadStart

/-!
# One input visit or one copy of a padding cell

Each visit starts and ends at the origin. The saved boundary stays
fixed when the used track grows, so the new cells are never copied
again during the same doubling.
-/

namespace PNP.Pure.Tape.Pad.ExPad

open PNP.Pure.Tape.Pad.Prefix

variable {Q Γ : Type} {d n : Nat}
variable (M : Machine Q Γ) (mark : Option Bool → Γ) (hd : 0 < d) (x : Word n)
variable (a i j w : Nat)

theorem read_one (r : Fin d) (lt : i < n) :
    Walk (wrapper M mark hd) (.inspect r) 0 (layout M mark x a i n a)
      (jump M (bump r)) 0 (layout M mark x a (i+1) n a) (tour i) :=
  let z := layout M mark x a i n a i
  have scan := Walk.right (wrapper M mark hd) (.inspect r) (layout M mark x a i n a) i
    (fun _ less => ite_eq_left (on less))
  have inside : z.raw.isSome = true := (input_flag x i).trans (on lt)
  have last : go M mark hd (.inspect r) z =
      ⟨.back (bump r),{z with outer := true},.stay⟩ :=
    check_yes (off (Nat.le_refl i)) inside
  have edge : Walk (wrapper M mark hd) (.inspect r) i (layout M mark x a i n a)
      (.back (bump r)) i (layout M mark x a (i+1) n a) 1 :=
    Walk.write (d := .stay)
      (last.trans (congrArg (fun v => Instruction.mk (Mode.back (bump r)) v Move.stay)
        (outer_at M mark x a i n a))) (outer_away M mark x a i n a)
  (scan.follow edge).follow (return_to M mark hd x a (i+1) n a (bump r) i)

theorem launch (r : Fin d) :
    Walk (wrapper M mark hd) (.inspect r) 0 (layout M mark x a n n a)
      (.run M.start) 0 (layout M mark x a n n a) (tour n) :=
  let z := layout M mark x a n n a n
  have scan := Walk.right (wrapper M mark hd) (.inspect r) (layout M mark x a n n a) n
    (fun _ less => ite_eq_left (on less))
  have outside : z.raw.isSome = false := (input_flag x n).trans (off (Nat.le_refl n))
  have last : go M mark hd (.inspect r) z = ⟨.back .launch,z,.stay⟩ :=
    check_no (off (Nat.le_refl n)) outside
  (scan.follow (Walk.pass (d := .stay) last)).follow (return_to M mark hd x a n n a .launch n)

theorem mark_one (lt : j < a) :
    Walk (wrapper M mark hd) .duplicate 0 (layout M mark x a i j w)
      .grow 0 (layout M mark x a i (j+1) w) (tour j) :=
  let z := layout M mark x a i j w j
  have scan := Walk.right (wrapper M mark hd) .duplicate (layout M mark x a i j w) j
    (fun _ less => ite_eq_left (on less))
  have last : go M mark hd .duplicate z = ⟨.back .grow,{z with inner := true},.stay⟩ :=
    check_yes (off (Nat.le_refl j)) (on lt)
  have edge : Walk (wrapper M mark hd) .duplicate j (layout M mark x a i j w)
      (.back .grow) j (layout M mark x a i (j+1) w) 1 :=
    Walk.write (d := .stay)
      (last.trans (congrArg (fun v => Instruction.mk (Mode.back .grow) v Move.stay)
        (inner_at M mark x a i j w))) (inner_away M mark x a i j w)
  (scan.follow edge).follow (return_to M mark hd x a i (j+1) w .grow j)

theorem write_one :
    Walk (wrapper M mark hd) .grow 0 (layout M mark x a i j w)
      .duplicate 0 (layout M mark x a i j (w+1)) (tour w) :=
  let z := layout M mark x a i j w w
  have scan := Walk.right (wrapper M mark hd) .grow (layout M mark x a i j w) w
    (fun _ less => ite_eq_left (on less))
  have last : go M mark hd .grow z = ⟨.back .duplicate,write mark z,.stay⟩ :=
    ite_eq_right (negative (off (Nat.le_refl w)))
  have edge : Walk (wrapper M mark hd) .grow w (layout M mark x a i j w)
      (.back .duplicate) w (layout M mark x a i j (w+1)) 1 :=
    Walk.write (d := .stay)
      (last.trans (congrArg (fun v => Instruction.mk (Mode.back .duplicate) v Move.stay)
        (write_at M mark x a i j w))) (write_away M mark x a i j w)
  (scan.follow edge).follow (return_to M mark hd x a i j (w+1) .duplicate w)

end PNP.Pure.Tape.Pad.ExPad

#print axioms PNP.Pure.Tape.Pad.ExPad.read_one
#print axioms PNP.Pure.Tape.Pad.ExPad.launch
#print axioms PNP.Pure.Tape.Pad.ExPad.mark_one
#print axioms PNP.Pure.Tape.Pad.ExPad.write_one
