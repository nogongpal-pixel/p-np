import PNP.PureHeadsScan

/-!
# Simulating one transition

An actual transition scans to the selected position, erases its old
mark while moving, sets its new mark, then returns. The new mark is
written even for a stationary or saturated move. Only the selected
coordinate may change.
-/

namespace PNP.Pure.Tape.Heads

variable {I Q : Type} {n : Nat} {C : Control I Q}
variable {x : Word n} {s : Scene I Q} {a : Nat → Cell C}

theorem Layout.inside_after (h : Layout C x s a) : destination C x s ≤ n :=
  shift_le (h.inside (chosen C s)) (command C x s).2

theorem Layout.after (h : Layout C x s a) :
    Layout C x (next C x s) (updated C x s a) :=
  h.move (chosen C s) (destination C x s) (command C x s).1 h.inside_after

theorem Layout.inspect (h : Layout C x s a) (go : C.exit s.label = none) :
    (machine C).rule (.scan s.label) (a (position C s)) =
      ⟨.place (command C x s).1 (chosen C s),
       paint C (chosen C s) false (a (position C s)),
       turn (look x (position C s)) (command C x s).2⟩ :=
  let p := position C s
  have hit : found C (C.key s.label) (a p) = true :=
    (h.positions (chosen C s) p).trans (ite_eq_left rfl)
  have cmd := congr (congrArg (C.act s.label) (h.boundary p)) (h.input p)
  have moved := congr (congrArg turn (h.input p)) (congrArg Prod.snd cmd)
  have entry := congr
    (congrArg (fun q d => Instruction.mk (Stage.place q (chosen C s))
      (paint C (chosen C s) false (a p)) d) (congrArg Prod.fst cmd)) moved
  (searching C go (a p)).trans ((ite_eq_left hit).trans entry)

theorem Layout.erase (h : Layout C x s a) (go : C.exit s.label = none) :
    Goes (machine C) (.scan s.label) (position C s) a
      (.place (command C x s).1 (chosen C s)) (destination C x s)
      (change C a (chosen C s) (position C s) false) 1 :=
  have step := Goes.tick (M := machine C) (q := .scan s.label) (a := a)
    (i := position C s) (h.inspect go)
  (congrArg (fun d => Goes (machine C) (.scan s.label) (position C s) a
      (.place (command C x s).1 (chosen C s)) d
      (change C a (chosen C s) (position C s) false) 1)
    (landed x (position C s) (command C x s).2)).mp step

theorem place (C : Control I Q) (q : Q) (i : I) (p : Nat) (a : Nat → Cell C) :
    Goes (machine C) (.place q i) p a (.back q) p (change C a i p true) 1 :=
  Goes.tick (d := .stay) (w := paint C i true (a p)) rfl

theorem step_bound {p d : Nat} (hp : p ≤ n) (hd : d ≤ n) :
    p+1+1+(d+1) ≤ 2*n+3 :=
  have le := Nat.add_le_add (Nat.succ_le_succ (Nat.succ_le_succ hp)) (Nat.succ_le_succ hd)
  have eq := congrArg Nat.succ ((Nat.succ_add (n+1) n).trans
    (congrArg Nat.succ (Nat.succ_add n n)))
  have twice := (Nat.mul_two n).symm.trans (Nat.mul_comm n 2)
  Nat.le_trans le (Nat.le_of_eq (eq.trans (congrArg (fun z => z+3) twice)))

theorem Layout.step (h : Layout C x s a) (go : C.exit s.label = none) :
    Goes (machine C) (.scan s.label) 0 a (.scan (next C x s).label) 0
      (updated C x s a) (2*n+3) :=
  have arrive := (h.scan go).follow (h.erase go)
  have write := place C (command C x s).1 (chosen C s) (destination C x s)
    (change C a (chosen C s) (position C s) false)
  have home := h.after.returning (command C x s).1 (destination C x s)
  ((arrive.follow write).follow home).weaken (step_bound (h.inside _) h.inside_after)

end PNP.Pure.Tape.Heads

#print axioms PNP.Pure.Tape.Heads.Layout.inside_after
#print axioms PNP.Pure.Tape.Heads.Layout.after
#print axioms PNP.Pure.Tape.Heads.Layout.inspect
#print axioms PNP.Pure.Tape.Heads.Layout.erase
#print axioms PNP.Pure.Tape.Heads.place
#print axioms PNP.Pure.Tape.Heads.step_bound
#print axioms PNP.Pure.Tape.Heads.Layout.step
