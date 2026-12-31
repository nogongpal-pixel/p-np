import PNP.PureExPadMachine

/-!
# Installing the origin and one padding cell

On the original input positions, all three length tracks are initially
set. The first new cell increases both the current length and the saved
length. The inner track continues to skip the whole original input.
-/

namespace PNP.Pure.Tape.Pad.ExPad

open PNP.Pure.Tape.Pad.Prefix

variable {Q Γ : Type} {d n : Nat}

theorem input_flag (x : Word n) (k : Nat) : (letter x k).isSome = flag n k := by
  rcases Nat.lt_or_ge k n with lt | ge
  · exact (congrArg Option.isSome (letter_in x lt)).trans (on lt).symm
  · exact (congrArg Option.isSome (letter_out x ge)).trans (off ge).symm

variable (M : Machine Q Γ) (mark : Option Bool → Γ) (hd : 0 < d) (x : Word n)

def freshTape (k : Nat) := initialSymbol M mark (letter x k)

theorem initial_read (r : Option Bool) :
    plain (wrapper M mark hd) r = initialSymbol M mark r := by
  cases r <;> rfl

theorem loaded : Matches ((wrapper M mark hd).load x) .boot 0 (freshTape M mark x) :=
  ⟨rfl,rfl,fun k =>
    (letter_plain _ x k).symm.trans (initial_read M mark hd (letter x k))⟩

theorem origin_here :
    {freshTape M mark x 0 with origin := true} = layout M mark x n 0 n n 0 :=
  congrArg (fun b => cell M mark (letter x 0) true b false b b) (input_flag x 0)

theorem origin_away (k : Nat) (ne : k ≠ 0) :
    freshTape M mark x k = layout M mark x n 0 n n k :=
  let make := fun start active visited => cell M mark (letter x k) start active visited active active
  have eq := congr (congr (congrArg make (later ne).symm) (input_flag x k))
    (off (Nat.zero_le k)).symm
  eq

theorem boot :
    Walk (wrapper M mark hd) .boot 0 (freshTape M mark x)
      .seed 0 (layout M mark x n 0 n n) 1 :=
  Walk.write (d := .stay)
    (congrArg (fun z => Instruction.mk Mode.seed z Move.stay) (origin_here M mark x))
    (origin_away M mark x)

theorem return_to (a i j w : Nat) (dst : Dest d) (k : Nat) :
    Walk (wrapper M mark hd) (.back dst) k (layout M mark x a i j w)
      (jump M dst) 0 (layout M mark x a i j w) (k+1) :=
  have rewind := Walk.left (wrapper M mark hd) (.back dst) (layout M mark x a i j w) k
    (fun _ pos _ => ite_eq_right (negative (later (Nat.ne_of_gt pos))))
  rewind.follow (Walk.pass (d := .stay) rfl)

theorem insert_here :
    insert mark (layout M mark x n 0 n n n) = layout M mark x (n+1) 0 n (n+1) n :=
  (congrArg (fun b => cell M mark (letter x n) (first n) b (flag 0 n) (flag n n) b)
    (on (Nat.lt_succ_self n))).symm

theorem insert_away (k : Nat) (ne : k ≠ n) :
    layout M mark x n 0 n n k = layout M mark x (n+1) 0 n (n+1) k :=
  congrArg (fun b => cell M mark (letter x k) (first k) b (flag 0 k) (flag n k) b)
    (elsewhere ne)

theorem install :
    Walk (wrapper M mark hd) .seed 0 (layout M mark x n 0 n n)
      (.inspect (beginIndex hd)) 0 (layout M mark x (n+1) 0 n (n+1)) (tour n) :=
  let z := layout M mark x n 0 n n n
  let dst := Dest.inspect (beginIndex hd)
  have scan := Walk.right (wrapper M mark hd) .seed (layout M mark x n 0 n n) n
    (fun _ lt => ite_eq_left (on lt))
  have last : go M mark hd .seed z = ⟨.back dst,insert mark z,.stay⟩ :=
    ite_eq_right (negative (off (Nat.le_refl n)))
  have edge : Walk (wrapper M mark hd) .seed n (layout M mark x n 0 n n)
      (.back dst) n (layout M mark x (n+1) 0 n (n+1)) 1 :=
    Walk.write (d := .stay)
      (last.trans (congrArg (fun v => Instruction.mk (Mode.back dst) v Move.stay)
        (insert_here M mark x))) (insert_away M mark x)
  (scan.follow edge).follow (return_to M mark hd x (n+1) 0 n (n+1) dst n)

end PNP.Pure.Tape.Pad.ExPad

#print axioms PNP.Pure.Tape.Pad.ExPad.input_flag
#print axioms PNP.Pure.Tape.Pad.ExPad.initial_read
#print axioms PNP.Pure.Tape.Pad.ExPad.loaded
#print axioms PNP.Pure.Tape.Pad.ExPad.origin_here
#print axioms PNP.Pure.Tape.Pad.ExPad.origin_away
#print axioms PNP.Pure.Tape.Pad.ExPad.boot
#print axioms PNP.Pure.Tape.Pad.ExPad.return_to
#print axioms PNP.Pure.Tape.Pad.ExPad.insert_here
#print axioms PNP.Pure.Tape.Pad.ExPad.insert_away
#print axioms PNP.Pure.Tape.Pad.ExPad.install
