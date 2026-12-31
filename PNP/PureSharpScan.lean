import PNP.PureTraceOriginSize

/-!
# A linear-time sweep with one distinguished cell

The machine starts by marking the scanned cell and trying to move
left. Only a start at the left boundary sees the same mark again.
The rest of the computation alternates between removing a mark
and placing the next one on a nonblank cell.
-/

namespace PNP.Pure.Tape.TraceBound.Sharp.Scan

open Universal.TableauProof

abbrev Q := Option Origin.Pair
abbrev Cfg := Config Q Origin.Pair

def first : Q := none
def probe : Q := some (false,false)
def seek : Q := some (false,true)
def failure : Q := some (true,false)
def success : Q := some (true,true)

def marker : Origin.Pair := (true,true)
def empty : Origin.Pair := (true,false)
def marked (a : Origin.Pair) := a.1 && a.2

def rule : Q → Origin.Pair → Instruction Q Origin.Pair
  | none,a => if a.1 then ⟨failure,a,.stay⟩ else ⟨probe,marker,.left⟩
  | some (false,false),a =>
    if marked a then ⟨seek,empty,.right⟩ else ⟨failure,a,.stay⟩
  | some (false,true),a =>
    if a.1 then ⟨success,a,.stay⟩ else ⟨probe,marker,.stay⟩
  | some (true,b),a => ⟨some (true,b),a,.stay⟩

def machine : Machine Q Origin.Pair where
  states := none :: Origin.entries.map some
  symbols := Origin.entries
  allStates := fun
    | none => .head _
    | some p => .tail _ (mapped_mem some (Origin.contains p))
  allSymbols := Origin.contains
  stateEq := inferInstance
  symbolEq := inferInstance
  start := first
  blank := empty
  code := fun b => (false,b)
  distinct := fun eq => Bool.false_ne_true (congrArg Prod.snd eq)
  nonblank := fun _ eq => Bool.false_ne_true (congrArg Prod.fst eq)
  rule := rule
  accept := fun | none => false | some p => p.1 && p.2
  halted := fun | none => false | some p => p.1
  absorbing := by
    rintro (_ | ⟨(_ | _),v⟩) ok a
    · exact (Bool.false_ne_true ok).elim
    · exact (Bool.false_ne_true ok).elim
    · rfl

variable {m n i h : Nat} {c : Cfg} {y : Word m}

theorem legal : Legal machine 5 :=
  ⟨by decide,Nat.le_refl _,Nat.le_succ _⟩

theorem plain (y : Word m) (i : Nat) : marked ((machine.load y).cells i) = false :=
  Origin.ordinary y i

theorem cell_in (y : Word m) (inside : i < m) : ((machine.load y).cells i).1 = false :=
  congrArg Prod.fst (show (machine.load y).cells i = machine.code (y ⟨i,inside⟩) from
    dite_eq_left inside)

theorem end_cell (y : Word m) : (machine.load y).cells m = empty :=
  dite_eq_right (Nat.lt_irrefl m)

def Goes (c : Cfg) (q : Q) (a : Origin.Pair) (mv : Move) :=
  rule c.state (c.cells c.head) = ⟨q,a,mv⟩

theorem next {q : Q} {a : Origin.Pair} {mv : Move}
    (run : Goes c q a mv) :
    (machine.step c).state = q ∧ (machine.step c).head = advance c.head mv ∧
    (machine.step c).cells c.head = a :=
  ⟨congrArg Instruction.next run,
    congrArg (fun d : Instruction Q Origin.Pair => advance c.head d.move) run,
    (changed machine c).trans (congrArg Instruction.write run)⟩

def Probe (y : Word m) (i : Nat) (c : Cfg) :=
  c.state = probe ∧ c.head = i ∧ c.cells i = marker ∧
    (∀ j, j ≠ i → marked (c.cells j) = false) ∧
    (∀ j, i < j → c.cells j = (machine.load y).cells j)

def Seek (y : Word m) (i : Nat) (c : Cfg) :=
  c.state = seek ∧ c.head = i ∧
    (∀ j, marked (c.cells j) = false) ∧
    (∀ j, i ≤ j → c.cells j = (machine.load y).cells j)

theorem place {mv : Move} (run : Goes c probe marker mv)
    (pos : c.head = i) (stay : advance c.head mv = i)
    (clean : ∀ j, marked (c.cells j) = false)
    (tail : ∀ j, i ≤ j → c.cells j = (machine.load y).cells j) :
    Probe y i (machine.step c) := by
  have h := next run
  refine ⟨h.1,h.2.1.trans stay,pos ▸ h.2.2,?_,?_⟩
  · intro j ne
    rw [untouched machine c (fun eq => ne (eq.trans pos))]
    exact clean j
  · intro j lt
    exact (untouched machine c (fun eq => Nat.ne_of_lt lt (eq.trans pos).symm)).trans
      (tail j (Nat.le_of_lt lt))

theorem start (y : Word m) (pos : 0 < m) :
    Probe y 0 (machine.after y 1) := by
  have run : Goes (machine.load y) probe marker .left :=
    ite_eq_right (fun eq => Bool.false_ne_true ((cell_in y pos).symm.trans eq))
  exact place run rfl rfl (plain y) (fun _ _ => rfl)

theorem move (h : Probe y i c) : Seek y (i+1) (machine.step c) := by
  have run : Goes c seek empty .right := by
    unfold Goes
    rw [h.1,h.2.1,h.2.2.1]
    rfl
  have step := next run
  refine ⟨step.1,step.2.1.trans (congrArg Nat.succ h.2.1),?_,?_⟩
  · intro j
    if eq : j = c.head then
      rw [eq,step.2.2]
      rfl
    else
      rw [untouched machine c eq]
      exact h.2.2.2.1 j (fun e => eq (e.trans h.2.1.symm))
  · intro j lt
    exact (untouched machine c (fun eq => Nat.ne_of_lt lt (eq.trans h.2.1).symm)).trans
      (h.2.2.2.2 j lt)

theorem continue_scan (h : Seek y i c) (inside : i < m) :
    Probe y i (machine.step c) := by
  have run : Goes c probe marker .stay := by
    unfold Goes
    rw [h.1,h.2.1,h.2.2.2 i (Nat.le_refl i)]
    exact ite_eq_right (fun eq => Bool.false_ne_true ((cell_in y inside).symm.trans eq))
  exact place run h.2.1 h.2.1 h.2.2.1 h.2.2.2

theorem probing (y : Word m) (inside : i < m) :
    Probe y i (machine.after y (i*2+1)) := by
  induction i with
  | zero =>
    rw [Nat.zero_mul]
    exact start y inside
  | succ i ih =>
    rw [Nat.succ_mul]
    exact continue_scan (move (ih (Nat.le_of_succ_le inside))) inside

theorem seeking (y : Word m) (pos : 0 < i) (inside : i ≤ m) :
    Seek y i (machine.after y (i*2)) := by
  cases i with
  | zero => exact (Nat.lt_irrefl _ pos).elim
  | succ i =>
    rw [Nat.succ_mul]
    exact move (probing y inside)

theorem complete (y : Word m) (positive : 0 < m) :
    let c := machine.after y (m*2+1)
    c.state = success ∧ c.head = m ∧ c.cells m = empty := by
  have h := seeking y positive (Nat.le_refl _)
  have run : Goes (machine.after y (m*2)) success empty .stay := by
    unfold Goes
    rw [h.1,h.2.1,h.2.2.2 m (Nat.le_refl _),end_cell]
    rfl
  have step := next run
  have cell := step.2.2
  rw [h.2.1] at cell
  exact ⟨step.1,step.2.1.trans h.2.1,cell⟩

theorem timely : Timely machine := by
  refine ⟨fun m => m*2+1,.add (.mul .variableN (.constant 2)) (.constant 1),?_⟩
  intro m y
  cases m with
  | zero => rfl
  | succ m => exact congrArg machine.halted (complete y (Nat.zero_lt_succ _)).1

theorem accepted {x : Word n} (pos : 0 < n) (late : (n+n)*2+1 ≤ 2^n) :
    Accepts machine x := by
  have endState := (complete (fullInput x) (Nat.lt_add_right n pos)).1
  have stop : machine.halted (machine.after (fullInput x) ((n+n)*2+1)).state = true :=
    congrArg machine.halted endState
  exact congrArg machine.accept ((machine.stable (fullInput x) stop late).trans endState)

end PNP.Pure.Tape.TraceBound.Sharp.Scan

#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.legal
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.plain
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.cell_in
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.end_cell
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.next
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.place
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.start
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.move
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.continue_scan
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.probing
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.seeking
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.complete
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.timely
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.accepted
