import PNP.PurePad

/-!
# A finite control for reading the result after a prescribed number of steps

Alongside the simulated tape, a track holds spent positions, unused tokens
and the end of the block. A separate bit marks the simulated head. After k
steps the first unspent position is n+k, weakly to the right of the head.
This makes it possible to return to the mark without a left end marker.
-/

namespace PNP.Pure.Tape.Pad.Clocked

abbrev Phase := Bool × Bool
abbrev Control (Q : Type) := Q × Phase
abbrev Cell (Γ : Type) := Γ × Option Bool × Bool

def ready : Phase := (false,false)
def seek : Phase := (false,true)
def back : Phase := (true,false)
def done : Phase := (true,true)

variable {Q Γ : Type} (M : Machine Q Γ)

def token : Cell Γ := (M.blank,some true,false)

def finished (s : Control Q) : Bool := s.2.1 && s.2.2

def tick (s : Control Q) (a : Cell Γ) : Instruction (Control Q) (Cell Γ) :=
  if finished s then ⟨s,a,.stay⟩
  else if s.2.1 then
    if a.2.2 then
      let r := M.rule s.1 a.1
      ⟨(r.next,ready),(r.write,some false,false),r.move⟩
    else ⟨s,a,.left⟩
  else if s.2.2 then
    match a.2.1 with
    | none => ⟨(s.1,done),a,.stay⟩
    | some false => ⟨s,a,.right⟩
    | some true => ⟨(s.1,back),(a.1,some false,a.2.2),.stay⟩
  else ⟨(s.1,seek),(a.1,a.2.1,true),.stay⟩

def tags := [none,some false,some true]

theorem tag_mem : ∀ t : Option Bool, t ∈ tags
  | none => .head _
  | some false => .tail _ (.head _)
  | some true => .tail _ (.tail _ (.head _))

def machine : Machine (Control Q) (Cell Γ) where
  states := cross Prod.mk (cross Prod.mk Lift.bits Lift.bits) M.states
  symbols := cross Prod.mk (cross Prod.mk Lift.bits tags) M.symbols
  allStates q := cross_has Prod.mk (M.allStates q.1)
    (cross_has Prod.mk (Lift.allBits q.2.1) (Lift.allBits q.2.2))
  allSymbols a := cross_has Prod.mk (M.allSymbols a.1)
    (cross_has Prod.mk (tag_mem a.2.1) (Lift.allBits a.2.2))
  stateEq := letI := M.stateEq; inferInstance
  symbolEq := letI := M.symbolEq; inferInstance
  start := (M.start,ready)
  blank := (M.blank,none,false)
  code b := (M.code b,some false,false)
  distinct h := M.distinct (congrArg Prod.fst h)
  nonblank b h := M.nonblank b (congrArg Prod.fst h)
  rule := tick M
  accept s := M.accept s.1
  halted := finished
  absorbing _ h _ := ite_eq_left h

/-- Positions below l are spent, those in [l,r) are tokens, r marks the end. -/
def band (l r i : Nat) : Option Bool :=
  if i < l then some false else if i < r then some true else none

def dark : Nat → Bool := fun _ => false

def mark (h i : Nat) := if i = h then true else false

def ink (v : Config Q Γ) (l r : Nat) (p : Nat → Bool) (i : Nat) : Cell Γ :=
  (v.cells i,band l r i,p i)

/-- The physical position h may differ from the simulated position v.head. -/
def Encodes (z : Config (Control Q) (Cell Γ)) (v : Config Q Γ)
    (k : Phase) (h l r : Nat) (p : Nat → Bool) :=
  z.state = (v.state,k) ∧ z.head = h ∧ ∀ i, z.cells i = ink v l r p i

variable {z : Config (Control Q) (Cell Γ)} {v w : Config Q Γ}
  {k k' : Phase} {h l l' r : Nat} {p p' : Nat → Bool}

/-- A local rule check and pointwise preservation off the scanned square. -/
theorem paint (d : Move) (ok : Encodes z v k h l r p)
    (rule : tick M (v.state,k) (ink v l r p h) =
      ⟨(w.state,k'),ink w l' r p' h,d⟩)
    (rest : ∀ i, i ≠ h → ink v l r p i = ink w l' r p' i) :
    Encodes ((machine M).step z) w k' (advance h d) l' r p' :=
  have read := (congrArg z.cells ok.2.1).trans (ok.2.2 h)
  have op := (congr (congrArg (tick M) ok.1) read).trans rule
  ⟨congrArg Instruction.next op,
    congr (congrArg advance ok.2.1) (congrArg Instruction.move op),
    fun i => match Nat.decEq i h with
    | .isTrue eq => (ite_eq_left (eq.trans ok.2.1.symm)).trans
        ((congrArg Instruction.write op).trans (congrArg (ink w l' r p') eq.symm))
    | .isFalse ne => (ite_eq_right (fun same => ne (same.trans ok.2.1))).trans
        ((ok.2.2 i).trans (rest i ne))⟩

theorem mark_here (i : Nat) : mark i i = true := ite_eq_left rfl

theorem mark_away {i : Nat} (ne : i ≠ h) : mark h i = false := ite_eq_right ne

theorem stamp (ok : Encodes z v ready v.head l r dark) :
    Encodes ((machine M).step z) v seek v.head l r (mark v.head) :=
  paint M .stay ok
    (congrArg (fun b => (⟨(v.state,seek),(v.cells v.head,band l r v.head,b),.stay⟩ :
      Instruction (Control Q) (Cell Γ))) (mark_here _).symm)
    (fun i ne => congrArg (fun b => (v.cells i,band l r i,b)) (mark_away ne).symm)

theorem spent (r : Nat) (lt : h < l) : band l r h = some false := ite_eq_left lt

theorem band_at (lt : l < r) : band l r l = some true :=
  (ite_eq_right (Nat.lt_irrefl l)).trans (ite_eq_left lt)

theorem band_end (r : Nat) : band r r r = none :=
  (ite_eq_right (Nat.lt_irrefl r)).trans (ite_eq_right (Nat.lt_irrefl r))

theorem charge_else {i : Nat} (r : Nat) (ne : i ≠ l) :
    band l r i = band (l+1) r i :=
  (Nat.lt_or_ge i l).elim
    (fun lt => (spent r lt).trans (spent r (Nat.lt_succ_of_lt lt)).symm)
    (fun le => (ite_eq_right (Nat.not_lt_of_ge le)).trans
      (ite_eq_right (fun low => ne (Nat.le_antisymm (Nat.le_of_lt_succ low) le))).symm)

theorem ink_tag {i : Nat} {tag : Option Bool} (eq : band l r i = tag) :
    ink v l r p i = (v.cells i,tag,p i) :=
  congrArg (fun b => (v.cells i,b,p i)) eq

theorem forward (ok : Encodes z v seek h l r p) (lt : h < l) :
    Encodes ((machine M).step z) v seek (h+1) l r p :=
  have letter := ink_tag (v := v) (p := p) (spent r lt)
  paint M .right ok
    ((congrArg (tick M (v.state,seek)) letter).trans
      (congrArg (fun a => (⟨(v.state,seek),a,.right⟩ :
        Instruction (Control Q) (Cell Γ))) letter.symm))
    (fun _ _ => rfl)

theorem charge (ok : Encodes z v seek l l r p) (lt : l < r) :
    Encodes ((machine M).step z) v back l (l+1) r p :=
  have read := ink_tag (v := v) (p := p) (band_at lt)
  have write := ink_tag (v := v) (p := p) (spent r (Nat.lt_succ_self l))
  paint M .stay ok
    ((congrArg (tick M (v.state,seek)) read).trans
      (congrArg (fun a => (⟨(v.state,back),a,.stay⟩ :
        Instruction (Control Q) (Cell Γ))) write.symm))
    (fun i ne => congrArg (fun tag => (v.cells i,tag,p i)) (charge_else r ne))

theorem finish (ok : Encodes z v seek r r r p) :
    Encodes ((machine M).step z) v done r r r p :=
  have letter := ink_tag (v := v) (p := p) (band_end r)
  paint M .stay ok
    ((congrArg (tick M (v.state,seek)) letter).trans
      (congrArg (fun a => (⟨(v.state,done),a,.stay⟩ :
        Instruction (Control Q) (Cell Γ))) letter.symm))
    (fun _ _ => rfl)

theorem rewind (ok : Encodes z v back (h+1) l r (mark v.head)) (ne : h+1 ≠ v.head) :
    Encodes ((machine M).step z) v back h l r (mark v.head) :=
  have letter : ink v l r (mark v.head) (h+1) =
      (v.cells (h+1),band l r (h+1),false) :=
    congrArg (fun b => (v.cells (h+1),band l r (h+1),b)) (mark_away ne)
  paint M .left ok
    ((congrArg (tick M (v.state,back)) letter).trans
      (congrArg (fun a => (⟨(v.state,back),a,.left⟩ :
        Instruction (Control Q) (Cell Γ))) letter.symm))
    (fun _ _ => rfl)

/-- At the mark a whole simulated transition uses the original move, including
left at position zero. Its destination does not need to be marked yet. -/
theorem execute (ok : Encodes z v back v.head l r (mark v.head)) (lt : v.head < l) :
    Encodes ((machine M).step z) (M.step v) ready (M.step v).head l r dark :=
  let a := M.rule v.state (v.cells v.head)
  have read : ink v l r (mark v.head) v.head = (v.cells v.head,some false,true) :=
    (ink_tag (spent r lt)).trans (congrArg (fun b => (v.cells v.head,some false,b)) (mark_here _))
  have wrote : (M.step v).cells v.head = a.write := ite_eq_left rfl
  have write : ink (M.step v) l r dark v.head = (a.write,some false,false) :=
    (ink_tag (spent r lt)).trans (congrArg (fun c => (c,some false,false)) wrote)
  paint M a.move ok
    ((congrArg (tick M (v.state,back)) read).trans
      (congrArg (fun b => (⟨(a.next,ready),b,a.move⟩ :
        Instruction (Control Q) (Cell Γ))) write.symm))
    (fun i ne =>
      have same : (M.step v).cells i = v.cells i := ite_eq_right ne
      (congrArg (fun b => (v.cells i,band l r i,b)) (mark_away ne)).trans
        (congrArg (fun c => (c,band l r i,false)) same.symm))

theorem initial {n : Nat} (x : Word n) (m : Nat) :
    Encodes (start (machine M) (token M) x m) (M.load x) ready 0 n (n+m) dark :=
  ⟨rfl,rfl,fun i =>
    (Nat.lt_or_ge i n).elim
      (fun lt =>
        have read : (M.load x).cells i = M.code (x ⟨i,lt⟩) := dite_eq_left lt
        (dite_eq_left lt).trans (((ink_tag (spent (n+m) lt)).trans
          (congrArg (fun c => (c,some false,false)) read)).symm))
      (fun le =>
        have no := Nat.not_lt_of_ge le
        have read : (M.load x).cells i = M.blank := dite_eq_right no
        (dite_eq_right no).trans <|
          (Nat.lt_or_ge i (n+m)).elim
            (fun live =>
              have tag : band n (n+m) i = some true :=
                (ite_eq_right no).trans (ite_eq_left live)
              (ite_eq_left live).trans (((ink_tag tag).trans
                (congrArg (fun c => (c,some true,false)) read)).symm))
            (fun out =>
              have tag : band n (n+m) i = none :=
                (ite_eq_right no).trans (ite_eq_right (Nat.not_lt_of_ge out))
              (ite_eq_right (Nat.not_lt_of_ge out)).trans (((ink_tag tag).trans
                (congrArg (fun c => (c,none,false)) read)).symm)))⟩

end PNP.Pure.Tape.Pad.Clocked

#print axioms PNP.Pure.Tape.Pad.Clocked.machine
#print axioms PNP.Pure.Tape.Pad.Clocked.paint
#print axioms PNP.Pure.Tape.Pad.Clocked.stamp
#print axioms PNP.Pure.Tape.Pad.Clocked.forward
#print axioms PNP.Pure.Tape.Pad.Clocked.charge
#print axioms PNP.Pure.Tape.Pad.Clocked.finish
#print axioms PNP.Pure.Tape.Pad.Clocked.rewind
#print axioms PNP.Pure.Tape.Pad.Clocked.execute
#print axioms PNP.Pure.Tape.Pad.Clocked.initial
