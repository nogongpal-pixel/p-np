import PNP.PureAntiCover

/-!
# Adding a fresh letter that cannot occur in a real computation

The old transitions are preserved. The sole accepting state is new, and
only the new letter in a nonhalting state can take the head there.
A one-mode region excludes that letter at every column simultaneously.
-/

namespace PNP.Pure.Tape.TraceBound.Anti.Mask

open Universal.TableauProof

variable {Q Γ : Type} (M : Machine Q Γ) {n L R u : Nat}

abbrev Lifted (Q Γ : Type) := Config (Option Q) (Option Γ)

def rule : Option Q → Option Γ → Instruction (Option Q) (Option Γ)
  | none,a => ⟨none,a,.stay⟩
  | some s,none =>
    if M.halted s = true then ⟨some s,none,.stay⟩ else ⟨none,none,.stay⟩
  | some s,some a =>
    let r := M.rule s a
    ⟨some r.next,some r.write,r.move⟩

def stop : Option Q → Bool
  | none => true
  | some s => M.halted s

theorem absorb (q : Option Q) (h : stop M q = true) (a : Option Γ) :
    rule M q a = ⟨q,a,.stay⟩ := by
  cases q with
  | none => rfl
  | some s =>
    cases a with
    | none => exact ite_eq_left h
    | some a =>
      change (let r := M.rule s a
              Instruction.mk (some r.next) (some r.write) r.move) = _
      rw [M.absorbing s h a]

def machine : Machine (Option Q) (Option Γ) where
  states := none :: M.states.map some
  symbols := none :: M.symbols.map some
  allStates := fun
    | none => .head _
    | some s => .tail _ (mapped_mem some (M.allStates s))
  allSymbols := fun
    | none => .head _
    | some a => .tail _ (mapped_mem some (M.allSymbols a))
  stateEq := by letI := M.stateEq; exact inferInstance
  symbolEq := by letI := M.symbolEq; exact inferInstance
  start := some M.start
  blank := some M.blank
  code := fun b => some (M.code b)
  distinct := fun eq => M.distinct (Option.some.inj eq)
  nonblank := fun b eq => M.nonblank b (Option.some.inj eq)
  rule := rule M
  accept := Option.isNone
  halted := stop M
  absorbing := absorb M

def Copy (c : Config Q Γ) (v : Lifted Q Γ) :=
  v.state = some c.state ∧ v.head = c.head ∧ ∀ i, v.cells i = some (c.cells i)

theorem load (x : Word n) : Copy (M.load x) ((machine M).load x) := by
  refine ⟨rfl,rfl,?_⟩
  intro i
  if hi : i < n then
    have read : (M.load x).cells i = M.code (x ⟨i,hi⟩) := dite_eq_left hi
    rw [read]
    exact dite_eq_left hi
  else
    have blank : (M.load x).cells i = M.blank := dite_eq_right hi
    rw [blank]
    exact dite_eq_right hi

theorem step {c : Config Q Γ} {v : Lifted Q Γ} (h : Copy c v) :
    Copy (M.step c) ((machine M).step v) := by
  let r := M.rule c.state (c.cells c.head)
  have key : (machine M).rule v.state (v.cells v.head) =
      ⟨some r.next,some r.write,r.move⟩ := by
    rw [h.1,h.2.1,h.2.2]
    rfl
  refine ⟨congrArg Instruction.next key,
    congr (congrArg advance h.2.1) (congrArg Instruction.move key),?_⟩
  intro i
  if eq : i = v.head then
    subst i
    have now := (changed (machine M) v).trans (congrArg Instruction.write key)
    have old := (congrArg (M.step c).cells h.2.1).trans (changed M c)
    exact now.trans (congrArg some old.symm)
  else
    have ne : i ≠ c.head := fun e => eq (e.trans h.2.1.symm)
    exact (untouched (machine M) v eq).trans ((h.2.2 i).trans
      (congrArg some (untouched M c ne).symm))

theorem copy (x : Word n) (t : Nat) : Copy (M.after x t) ((machine M).after x t) := by
  induction t with
  | zero => exact load M x
  | succ _ ih => exact step M ih

theorem empty {p : Nat → Nat} (fast : ∀ n (x : Word n), M.halted (M.after x (p n)).state = true) :
    (machine M).Decides p (fun _ _ => False) := by
  intro n x
  have eq := (copy M x (p n)).1
  exact ⟨(congrArg (machine M).halted eq).trans (fast n x),False.elim,
    fun yes => Bool.false_ne_true ((congrArg (machine M).accept eq).symm.trans yes)⟩

def region (x : Word n) (L : Nat) : Region (machine M) x L Unit where
  rank := fun _ => 0
  fits := fun _ => Nat.zero_le _
  injects := fun _ _ _ => rfl
  root := ()
  zero := rfl
  onRow := fun _ q _ => ∃ s, q = some s
  possible := fun _ _ _ _ a => ∃ b, a = some b
  base := ⟨_,rfl⟩
  given := fun i _ => ⟨_,(load M x).2.2 i⟩
  good := by
    rintro _ _ _ _ _ ⟨s,rfl⟩ _ yes
    exact (Bool.false_ne_true yes).elim
  step := by
    rintro _ _ _ _ _ ⟨s,rfl⟩ ⟨a,rfl⟩ _ _ _
    exact ⟨(),⟨_,rfl⟩,⟨_,rfl⟩,fun _ _ _ _ old => old⟩

theorem brief (legal : Legal (machine M) R) {x : Word n}
    (read : Starts (code (machine M) R) x) : Brief (machine M) x R (n+n) :=
  realize_region legal read ⟨region M x (n+n)⟩

theorem coverable (legal : Legal (machine M) R) : Coverable (machine M) := by
  let x := code (machine M) R
  have read : Starts x x := ⟨Nat.le_refl _,fun _ _ => rfl⟩
  exact ⟨R,legal,fun _ => ⟨_,x,read,brief M legal read⟩⟩

end PNP.Pure.Tape.TraceBound.Anti.Mask

#print axioms PNP.Pure.Tape.TraceBound.Anti.Mask.absorb
#print axioms PNP.Pure.Tape.TraceBound.Anti.Mask.load
#print axioms PNP.Pure.Tape.TraceBound.Anti.Mask.step
#print axioms PNP.Pure.Tape.TraceBound.Anti.Mask.copy
#print axioms PNP.Pure.Tape.TraceBound.Anti.Mask.empty
#print axioms PNP.Pure.Tape.TraceBound.Anti.Mask.brief
#print axioms PNP.Pure.Tape.TraceBound.Anti.Mask.coverable
