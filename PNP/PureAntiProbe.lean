import PNP.PureAntiPacking

/-!
# A deterministic source of incompatible rows

The head repeatedly returns to the origin. It then scans to a pair of
matching markers. The pair takes three colors at each position. At the
end of the word the head returns home and rejects. A mismatch would
instead lead to an accepting halt.
-/

namespace PNP.Pure.Tape.TraceBound.Anti.Probe

set_option genInjectivity false

inductive Color where
  | one | two | three
  deriving DecidableEq

inductive Ink where
  | bit (b : Bool)
  | blank | origin | clear
  | first (d : Color)
  | second (d : Color)
  deriving DecidableEq

inductive State where
  | boot | place | fill | back | seek
  | expect (d : Color)
  | finish | pass | stop
  deriving DecidableEq

def states : List State :=
  [.boot,.place,.fill,.back,.seek,.expect .one,.expect .two,.expect .three,
    .finish,.pass,.stop]

def inks : List Ink :=
  [.bit false,.bit true,.blank,.origin,.clear,.first .one,.first .two,.first .three,
    .second .one,.second .two,.second .three]

theorem full_states : ∀ s : State, s ∈ states
  | .boot => .head _
  | .place => .tail _ (.head _)
  | .fill => .tail _ (.tail _ (.head _))
  | .back => .tail _ (.tail _ (.tail _ (.head _)))
  | .seek => .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  | .expect .one => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  | .expect .two => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  | .expect .three => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  | .finish => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
  | .pass => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
  | .stop => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))

theorem full_inks : ∀ a : Ink, a ∈ inks
  | .bit false => .head _
  | .bit true => .tail _ (.head _)
  | .blank => .tail _ (.tail _ (.head _))
  | .origin => .tail _ (.tail _ (.tail _ (.head _)))
  | .clear => .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  | .first .one => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  | .first .two => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  | .first .three => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  | .second .one => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
  | .second .two => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
  | .second .three => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))

def firstOut : Color → Ink
  | .one => .first .two
  | .two => .first .three
  | .three => .clear

def matched : Color → Instruction State Ink
  | .one => ⟨.back,.second .two,.left⟩
  | .two => ⟨.back,.second .three,.left⟩
  | .three => ⟨.fill,.first .one,.right⟩

def scan : Ink → Instruction State Ink
  | .first d => ⟨.expect d,firstOut d,.right⟩
  | .bit b => ⟨.seek,.bit b,.right⟩
  | .blank => ⟨.seek,.blank,.right⟩
  | .origin => ⟨.seek,.origin,.right⟩
  | .clear => ⟨.seek,.clear,.right⟩
  | .second d => ⟨.seek,.second d,.right⟩

def rule : State → Ink → Instruction State Ink
  | .boot,a => if a = .blank then ⟨.stop,.blank,.stay⟩ else ⟨.place,.origin,.right⟩
  | .place,a => if a = .blank then ⟨.finish,.blank,.left⟩ else ⟨.fill,.first .one,.right⟩
  | .fill,a => if a = .blank then ⟨.finish,.blank,.left⟩ else ⟨.back,.second .one,.left⟩
  | .back,a => if a = .origin then ⟨.seek,.origin,.stay⟩ else ⟨.back,a,.left⟩
  | .seek,a => scan a
  | .expect d,a => if a = .second d then matched d else ⟨.pass,a,.stay⟩
  | .finish,a => if a = .origin then ⟨.stop,.origin,.stay⟩ else ⟨.finish,a,.left⟩
  | .pass,a => ⟨.pass,a,.stay⟩
  | .stop,a => ⟨.stop,a,.stay⟩

def halted : State → Bool
  | .stop | .pass => true
  | .boot | .place | .fill | .back | .seek | .expect _ | .finish => false

def accepts : State → Bool
  | .pass => true
  | .boot | .place | .fill | .back | .seek | .expect _ | .finish | .stop => false

def machine : Machine State Ink where
  states := states
  symbols := inks
  allStates := full_states
  allSymbols := full_inks
  stateEq := inferInstance
  symbolEq := inferInstance
  start := .boot
  blank := .blank
  code := .bit
  distinct := fun h => Ink.noConfusion h Bool.false_ne_true
  nonblank := fun _ h => nomatch h
  rule := rule
  accept := accepts
  halted := halted
  absorbing := by
    intro s hs a
    cases s <;> first | rfl | cases hs

abbrev Cfg := Config State Ink

def Here (c : Cfg) (s : State) (h : Nat) := c.state = s ∧ c.head = h

def Strip (c : Cfg) (i : Nat) :=
  c.cells 0 = .origin ∧ ∀ j, 0 < j → j < i → c.cells j = .clear

def Fresh (c : Cfg) (i n : Nat) :=
  ∀ j, i ≤ j →
    (j < n → ∃ b, c.cells j = .bit b) ∧ (n ≤ j → c.cells j = .blank)

def PairAt (c : Cfg) (n i : Nat) (d : Color) :=
  Strip c i ∧ c.cells i = .first d ∧ c.cells (i+1) = .second d ∧ Fresh c (i+2) n

def Snapshot (n i : Nat) (d : Color) (c : Cfg) :=
  Here c .seek 0 ∧ PairAt c n i d

def Front (n i : Nat) (c : Cfg) :=
  Here c .fill (i+1) ∧ Strip c i ∧ c.cells i = .first .one ∧ Fresh c (i+1) n

def Done (c : Cfg) := Here c .stop 0

theorem matched_rule (d : Color) : rule (.expect d) (.second d) = matched d :=
  ite_eq_left rfl

theorem mismatch_rule {d : Color} {a : Ink} (ne : a ≠ .second d) :
    rule (.expect d) a = ⟨.pass,a,.stay⟩ :=
  ite_eq_right ne

end PNP.Pure.Tape.TraceBound.Anti.Probe

#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.full_states
#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.full_inks
#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.matched_rule
#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.mismatch_rule
