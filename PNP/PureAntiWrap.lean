import PNP.PureAntiSeparation

/-!
# Preserving an arbitrary language

Only the first tape track changes during the preliminary sweeps.
At the returning stop state the second track is handed to the original
machine at the origin. A spurious mismatch accepts without a handoff.
-/

namespace PNP.Pure.Tape.TraceBound.Anti.Wrap

open Universal.TableauProof

variable {Q Γ : Type}

abbrev Control (Q : Type) := Sum Probe.State Q
abbrev Symbol (Γ : Type) := Probe.Ink × Γ
abbrev Wide (Q Γ : Type) := Config (Control Q) (Symbol Γ)

def statesAt (s : Q) : List (Control Q) :=
  .inr s :: Probe.states.map Sum.inl

def symbolsAt (a : Γ) : List (Symbol Γ) :=
  Probe.inks.map (fun b => (b,a))

variable (M : Machine Q Γ)

theorem every_state (s : Control Q) : s ∈ Catalogue.collect statesAt M.states := by
  cases s with
  | inl q =>
    exact Catalogue.collect_mem statesAt (M.allStates M.start)
      (.tail _ (mapped_mem Sum.inl (Probe.full_states q)))
  | inr q => exact Catalogue.collect_mem statesAt (M.allStates q) (.head _)

theorem every_symbol (a : Symbol Γ) : a ∈ Catalogue.collect symbolsAt M.symbols :=
  Catalogue.collect_mem symbolsAt (M.allSymbols a.2)
    (mapped_mem (fun b => (b,a.2)) (Probe.full_inks a.1))

def rule : Control Q → Symbol Γ → Instruction (Control Q) (Symbol Γ)
  | .inl q,a =>
    if q = .stop then ⟨.inr M.start,a,.stay⟩
    else
      let r := Probe.rule q a.1
      ⟨.inl r.next,(r.write,a.2),r.move⟩
  | .inr q,a =>
    let r := M.rule q a.2
    ⟨.inr r.next,(a.1,r.write),r.move⟩

def bit (b : Q → Bool) : Control Q → Bool
  | .inl q => Probe.accepts q
  | .inr q => b q

theorem absorb (s : Control Q) (stop : bit M.halted s = true) (a : Symbol Γ) :
    rule M s a = ⟨s,a,.stay⟩ := by
  cases s with
  | inl q => cases q <;> first | rfl | cases stop
  | inr q =>
    change (let r := M.rule q a.2; Instruction.mk (Sum.inr (α := Probe.State) r.next) (a.1,r.write) r.move) = _
    rw [M.absorbing q stop a.2]

def machine : Machine (Control Q) (Symbol Γ) where
  states := Catalogue.collect statesAt M.states
  symbols := Catalogue.collect symbolsAt M.symbols
  allStates := every_state M
  allSymbols := every_symbol M
  stateEq := by letI := M.stateEq; exact inferInstance
  symbolEq := by letI := M.symbolEq; exact inferInstance
  start := .inl .boot
  blank := (.blank,M.blank)
  code := fun b => (.bit b,M.code b)
  distinct := fun eq => M.distinct (congrArg Prod.snd eq)
  nonblank := fun b eq => M.nonblank b (congrArg Prod.snd eq)
  rule := rule M
  accept := bit M.accept
  halted := bit M.halted
  absorbing := absorb M

def Shadow (c : Probe.Cfg) (v : Wide Q Γ) :=
  v.state = .inl c.state ∧ v.head = c.head ∧ ∀ i, (v.cells i).1 = c.cells i

def Spare (v : Wide Q Γ) (f : Nat → Γ) := ∀ i, (v.cells i).2 = f i

def Active (c : Config Q Γ) (v : Wide Q Γ) :=
  v.state = .inr c.state ∧ v.head = c.head ∧ Spare v c.cells

variable {v : Wide Q Γ} {c : Probe.Cfg} {f : Nat → Γ} {n : Nat}

theorem shadow_load (x : Word n) :
    Shadow (Probe.machine.load x) ((machine M).load x) ∧
    Spare ((machine M).load x) (M.load x).cells := by
  have eq : ∀ i, ((machine M).load x).cells i =
      ((Probe.machine.load x).cells i,(M.load x).cells i) := by
    intro i
    if low : i < n then
      have left : (Probe.machine.load x).cells i = .bit (x ⟨i,low⟩) := dite_eq_left low
      have right : (M.load x).cells i = M.code (x ⟨i,low⟩) := dite_eq_left low
      rw [left,right]
      exact dite_eq_left low
    else
      have left : (Probe.machine.load x).cells i = .blank := dite_eq_right low
      have right : (M.load x).cells i = M.blank := dite_eq_right low
      rw [left,right]
      exact dite_eq_right low
  exact ⟨⟨rfl,rfl,fun i => congrArg Prod.fst (eq i)⟩,fun i => congrArg Prod.snd (eq i)⟩

theorem shadow_tick (proj : Shadow c v) (free : Spare v f) (go : c.state ≠ .stop) :
    Shadow (Probe.tick c) ((machine M).step v) ∧ Spare ((machine M).step v) f := by
  let r := Probe.machine.rule c.state (c.cells c.head)
  have inst : (machine M).rule v.state (v.cells v.head) =
      ⟨.inl r.next,(r.write,(v.cells v.head).2),r.move⟩ := by
    rw [proj.1]
    have first : (machine M).rule (.inl c.state) (v.cells v.head) =
        (let s := Probe.rule c.state (v.cells v.head).1
         ⟨.inl s.next,(s.write,(v.cells v.head).2),s.move⟩) := ite_eq_right go
    rw [first,proj.2.1,proj.2.2]
    rfl
  have here := (changed (machine M) v).trans (congrArg Instruction.write inst)
  refine ⟨⟨congrArg Instruction.next inst,
    congr (congrArg advance proj.2.1) (congrArg Instruction.move inst),?_⟩,?_⟩
  · intro i
    if eq : i = v.head then
      subst i
      exact (congrArg Prod.fst here).trans
        (((changed Probe.machine c).symm).trans (congrArg (Probe.tick c).cells proj.2.1.symm))
    else
      have ne : i ≠ c.head := fun h => eq (h.trans proj.2.1.symm)
      exact (congrArg Prod.fst (untouched (machine M) v eq)).trans
        ((proj.2.2 _).trans (untouched Probe.machine c ne).symm)
  · intro i
    if eq : i = v.head then
      subst i
      exact (congrArg Prod.snd here).trans (free _)
    else
      exact (congrArg Prod.snd (untouched (machine M) v eq)).trans (free _)

end PNP.Pure.Tape.TraceBound.Anti.Wrap

#print axioms PNP.Pure.Tape.TraceBound.Anti.Wrap.every_state
#print axioms PNP.Pure.Tape.TraceBound.Anti.Wrap.every_symbol
#print axioms PNP.Pure.Tape.TraceBound.Anti.Wrap.absorb
#print axioms PNP.Pure.Tape.TraceBound.Anti.Wrap.shadow_load
#print axioms PNP.Pure.Tape.TraceBound.Anti.Wrap.shadow_tick
