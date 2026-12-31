import PNP.PureBranchView

/-!
# Retaining two terminal states over the same word

Two independent tape tracks carry the same input in their own alphabets.
The first state is retained during a return to the origin and throughout
the second run. The combined terminal state therefore records both states.
-/

namespace PNP.Pure.Tape.Slice.Product

abbrev State (Q S : Type) := Option (Sum Q (Q × Option S))
abbrev Cell (Γ Δ : Type) := Bool × Γ × Δ

variable {Q Γ S Δ : Type}

def first (q : Q) : State Q S := some (.inl q)
def back (q : Q) : State Q S := some (.inr (q,none))
def last (q : Q) (s : S) : State Q S := some (.inr (q,some s))

theorem last_inj {q q' : Q} {s s' : S} (eq : last q s = last q' s') :
    q = q' ∧ s = s' :=
  have pair := Sum.inr.inj (Option.some.inj eq)
  ⟨congrArg Prod.fst pair, Option.some.inj (congrArg Prod.snd pair)⟩

variable (M : Machine Q Γ) (N : Machine S Δ)

def controls : List (State Q S) :=
  none :: ((M.states.map first ++ M.states.map back) ++ cross last N.states M.states)

theorem all_controls : ∀ q, q ∈ controls M N
  | none => .head _
  | some (.inl q) =>
    .tail _ (List.mem_append_left _ (List.mem_append_left _ (mapped_mem first (M.allStates q))))
  | some (.inr (q,none)) =>
    .tail _ (List.mem_append_left _ (List.mem_append_right _ (mapped_mem back (M.allStates q))))
  | some (.inr (q,some s)) =>
    .tail _ (List.mem_append_right _ (cross_has last (M.allStates q) (N.allStates s)))

def alphabet : List (Cell Γ Δ) :=
  cross Prod.mk (cross Prod.mk N.symbols M.symbols) Lift.bits

theorem all_letters (a : Cell Γ Δ) : a ∈ alphabet M N :=
  cross_has Prod.mk (Lift.allBits a.1)
    (cross_has Prod.mk (M.allSymbols a.2.1) (N.allSymbols a.2.2))

def step : State Q S → Cell Γ Δ → Instruction (State Q S) (Cell Γ Δ)
  | none, a => ⟨first M.start,(true,a.2),.stay⟩
  | some (.inl q), a =>
    if M.halted q then ⟨back q,a,.stay⟩ else
      let u := M.rule q a.2.1
      ⟨first u.next,(a.1,u.write,a.2.2),u.move⟩
  | some (.inr (q,none)), a =>
    if a.1 then ⟨last q N.start,a,.stay⟩ else ⟨back q,a,.left⟩
  | some (.inr (q,some s)), a =>
    let v := N.rule s a.2.2
    ⟨last q v.next,(a.1,a.2.1,v.write),v.move⟩

def flag (f : S → Bool) : State Q S → Bool
  | none => false
  | some (.inl _) => false
  | some (.inr (_,none)) => false
  | some (.inr (_,some s)) => f s

theorem absorbing (u : State Q S) (yes : flag N.halted u = true) (a : Cell Γ Δ) :
    step M N u a = ⟨u,a,.stay⟩ := by
  cases u with
  | none => exact nomatch yes
  | some u =>
    cases u with
    | inl q => exact nomatch yes
    | inr qs =>
      obtain ⟨q,tail⟩ := qs
      cases tail with
      | none => exact nomatch yes
      | some s =>
        exact congrArg (fun v : Instruction S Δ =>
          Instruction.mk (last q v.next) (a.1,a.2.1,v.write) v.move) (N.absorbing s yes _)

def machine : Machine (State Q S) (Cell Γ Δ) where
  states := controls M N
  symbols := alphabet M N
  allStates := all_controls M N
  allSymbols := all_letters M N
  stateEq := letI := M.stateEq; letI := N.stateEq; inferInstance
  symbolEq := letI := M.symbolEq; letI := N.symbolEq; inferInstance
  start := none
  blank := (false,M.blank,N.blank)
  code c := (false,M.code c,N.code c)
  distinct e := M.distinct (congrArg (fun a : Cell Γ Δ => a.2.1) e)
  nonblank b e := M.nonblank b (congrArg (fun a : Cell Γ Δ => a.2.1) e)
  rule := step M N
  accept := flag N.accept
  halted := flag N.halted
  absorbing := absorbing M N

def second (q : Q) : Branch.View N (machine M N) where
  pos := id
  inject _ _ := id
  state := last q
  read a := a.2.2
  valid _ _ := True
  halt _ := rfl
  accept _ := rfl
  rule _ _ _ _ := ⟨rfl,rfl,True.intro,rfl⟩

end PNP.Pure.Tape.Slice.Product

#print axioms PNP.Pure.Tape.Slice.Product.last_inj
#print axioms PNP.Pure.Tape.Slice.Product.all_controls
#print axioms PNP.Pure.Tape.Slice.Product.all_letters
#print axioms PNP.Pure.Tape.Slice.Product.absorbing
