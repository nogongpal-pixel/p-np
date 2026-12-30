import PNP.PureLiftTable

/-!
# Transition rule for paired triples and a strided work tape

The marker is on the first cell of the left triple. The last bit
popped at the right is the leftmost bit of that triple. No decision
about a tag is made before both triples are complete.
-/

namespace PNP.Pure.Tape.Lift

variable {Q Γ : Type}

def rawCell (M : Machine Q Γ) (b : Bool) : Cell Γ := (false,.raw b,M.blank)

def blankCell (M : Machine Q Γ) : Cell Γ := (false,.blank,M.blank)

def paint (a : Cell Γ) (k : Kind) : Cell Γ := (a.1,k,a.2.2)

def data (a : Cell Γ) (v : Γ) : Cell Γ := (a.1,a.2.1,v)

def select (t : Tag) (w : Bool) : Bool := t.2.1 || (t.2.2 && w)

def high (t : Tag) : Bool := (t.1 && t.2.1) || (t.1 && t.2.2) || (t.2.1 && t.2.2)

def valid (t : Tag) : Bool := (t.1 || t.2.1 || t.2.2) && !(high t)

def dispatch (t : Tag) (w : Bool) : State Q :=
  if valid t then .returning (select t w) else .answer (high t)

variable (M : Machine Q Γ)

def nextRun (q : Q) : Move → State Q
  | .left => .runLeft q false
  | .right => .runRight q false
  | .stay => .simulate q

def simulate (q : Q) (a : Cell Γ) : Instruction (State Q) (Cell Γ) :=
  let inst := M.rule q a.2.2
  ⟨nextRun inst.next inst.move, data a inst.write, inst.move⟩

def reject (a : Cell Γ) : Instruction (State Q) (Cell Γ) :=
  ⟨.answer false, a, .stay⟩

def rule (q : State Q) (a : Cell Γ) : Instruction (State Q) (Cell Γ) :=
  match q with
  | .start => ⟨.read, (true, a.2), .stay⟩
  | .read =>
    match a.2.1 with
    | .raw x => ⟨.second x, paint a .mark, .right⟩
    | .blank => ⟨.home, a, .stay⟩
    | .mark => reject a
  | .second x =>
    match a.2.1 with
    | .raw y => ⟨.third x y, paint a .blank, .right⟩
    | .blank | .mark => reject a
  | .third x y =>
    match a.2.1 with
    | .raw z => ⟨.seek (x,y,z), paint a .blank, .right⟩
    | .blank | .mark => reject a
  | .seek t =>
    match a.2.1 with
    | .raw _ => ⟨q, a, .right⟩
    | .blank | .mark => ⟨.popOne t, a, .left⟩
  | .popOne t =>
    match a.2.1 with
    | .raw _ => ⟨.popTwo t, paint a .blank, .left⟩
    | .blank | .mark => reject a
  | .popTwo t =>
    match a.2.1 with
    | .raw _ => ⟨.popThree t, paint a .blank, .left⟩
    | .blank | .mark => reject a
  | .popThree t =>
    match a.2.1 with
    | .raw w => ⟨dispatch t w, paint a .blank, .left⟩
    | .blank | .mark => reject a
  | .returning b =>
    match a.2.1 with
    | .mark => ⟨.skipOne, (a.1,.blank,M.code b), .right⟩
    | .blank | .raw _ => ⟨q, a, .left⟩
  | .skipOne => ⟨.skipTwo, a, .right⟩
  | .skipTwo => ⟨.read, a, .right⟩
  | .home =>
    if a.1 then ⟨.simulate M.start, a, .stay⟩ else ⟨.home, a, .left⟩
  | .answer _ => ⟨q, a, .stay⟩
  | .simulate r => simulate M r a
  | .runLeft r last => ⟨if last then .simulate r else .runLeft r true, a, .left⟩
  | .runRight r last => ⟨if last then .simulate r else .runRight r true, a, .right⟩

def observe (get : Q → Bool) (ans : Bool → Bool) : State Q → Bool
  | .simulate r => get r
  | .answer b => ans b
  | .start | .read | .second _ | .third _ _ | .seek _ | .popOne _ | .popTwo _
  | .popThree _ | .returning _ | .skipOne | .skipTwo | .home | .runLeft _ _ | .runRight _ _ =>
    false

def stopped := observe M.halted (fun _ => true)

def accepted := observe M.accept id

theorem absorbing (q : State Q) (halt : stopped M q = true) (a : Cell Γ) :
    rule M q a = ⟨q, a, .stay⟩ := by
  cases q <;> try exact Bool.noConfusion (show false = true from halt)
  · rfl
  · rename_i r
    exact congrArg (fun x : Instruction Q Γ =>
      Instruction.mk (nextRun x.next x.move) (data a x.write) x.move)
        (M.absorbing r halt a.2.2)

def machine : Machine (State Q) (Cell Γ) where
  states := states M
  symbols := symbols M
  allStates := allStates M
  allSymbols := allSymbols M
  stateEq := stateEq M.stateEq
  symbolEq := cellsEq M.symbolEq
  start := .start
  blank := blankCell M
  code := rawCell M
  distinct := fun h => nomatch h
  nonblank _ h := nomatch h
  rule := rule M
  accept := accepted M
  halted := stopped M
  absorbing := absorbing M

end PNP.Pure.Tape.Lift

#print axioms PNP.Pure.Tape.Lift.absorbing
