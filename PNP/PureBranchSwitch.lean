import PNP.PureBranchWords

/-!
# Choosing a machine by the leading bit

After the first step the physical head is on cell one. The second step
marks that position as the simulated origin. A left move there stays
in place. The two machines have independent state and symbol types.
-/

namespace PNP.Pure.Tape.Branch.Switch

abbrev State (Q R : Type) := Sum (Option Bool) (Sum Q R)
abbrev Cell (Γ Δ : Type) := Bool × Bool × Γ × Δ

variable {Q Γ R Δ : Type} {n : Nat}

def flags : List (Option Bool) := [none,some false,some true]

theorem all_flags : ∀ b, b ∈ flags
  | none => .head _
  | some false => .tail _ (.head _)
  | some true => .tail _ (.tail _ (.head _))

def marked (a : Cell Γ Δ) : Cell Γ Δ := (true,a.2)

def leftWrite (a : Cell Γ Δ) (v : Γ) : Cell Γ Δ := (a.1,a.2.1,v,a.2.2.2)

def rightWrite (a : Cell Γ Δ) (v : Δ) : Cell Γ Δ := (a.1,a.2.1,a.2.2.1,v)

def clamp (mark : Bool) : Move → Move
  | .left => if mark then .stay else .left
  | .stay => .stay
  | .right => .right

theorem clamp_ok (i : Nat) (mark : Bool) (same : mark = decide (i = 0)) (d : Move) :
    advance (i+1) (clamp mark d) = advance i d + 1 := by
  subst mark
  cases i <;> cases d <;> rfl

variable (M : Machine Q Γ) (N : Machine R Δ)

def states : List (State Q R) :=
  flags.map Sum.inl ++ (M.states.map Sum.inl ++ N.states.map Sum.inr).map Sum.inr

theorem all_states : ∀ q, q ∈ states M N
  | .inl b => List.mem_append_left _ (mapped_mem Sum.inl (all_flags b))
  | .inr (.inl q) => List.mem_append_right _
      (mapped_mem Sum.inr (List.mem_append_left _ (mapped_mem Sum.inl (M.allStates q))))
  | .inr (.inr q) => List.mem_append_right _
      (mapped_mem Sum.inr (List.mem_append_right _ (mapped_mem Sum.inr (N.allStates q))))

def alphabet : List (Cell Γ Δ) :=
  cross Prod.mk (cross Prod.mk (cross Prod.mk N.symbols M.symbols) Lift.bits) Lift.bits

theorem all_symbols (a : Cell Γ Δ) : a ∈ alphabet M N :=
  cross_has Prod.mk (Lift.allBits a.1) (cross_has Prod.mk (Lift.allBits a.2.1)
    (cross_has Prod.mk (M.allSymbols a.2.2.1) (N.allSymbols a.2.2.2)))

def choose (b : Bool) : State Q R :=
  if b then .inr (.inr N.start) else .inr (.inl M.start)

def rule : State Q R → Cell Γ Δ → Instruction (State Q R) (Cell Γ Δ)
  | .inl none, a => ⟨.inl (some a.2.1),a,.right⟩
  | .inl (some b), a => ⟨choose M N b,marked a,.stay⟩
  | .inr (.inl q), a =>
    let u := M.rule q a.2.2.1
    ⟨.inr (.inl u.next),leftWrite a u.write,clamp a.1 u.move⟩
  | .inr (.inr q), a =>
    let u := N.rule q a.2.2.2
    ⟨.inr (.inr u.next),rightWrite a u.write,clamp a.1 u.move⟩

def observe (f : Q → Bool) (g : R → Bool) : State Q R → Bool
  | .inl _ => false
  | .inr (.inl q) => f q
  | .inr (.inr q) => g q

theorem absorbing (q : State Q R) (yes : observe M.halted N.halted q = true) (a : Cell Γ Δ) :
    rule M N q a = ⟨q,a,.stay⟩ := by
  cases q with
  | inl => exact nomatch yes
  | inr running =>
    cases running with
    | inl q =>
      exact congrArg (fun d : Instruction Q Γ =>
        Instruction.mk (Sum.inr (Sum.inl d.next) : State Q R)
          (leftWrite a d.write) (clamp a.1 d.move)) (M.absorbing q yes a.2.2.1)
    | inr q =>
      exact congrArg (fun d : Instruction R Δ =>
        Instruction.mk (Sum.inr (Sum.inr d.next) : State Q R)
          (rightWrite a d.write) (clamp a.1 d.move)) (N.absorbing q yes a.2.2.2)

def machine : Machine (State Q R) (Cell Γ Δ) where
  states := states M N
  symbols := alphabet M N
  allStates := all_states M N
  allSymbols := all_symbols M N
  stateEq := letI := M.stateEq; letI := N.stateEq; inferInstance
  symbolEq := letI := M.symbolEq; letI := N.symbolEq; inferInstance
  start := .inl none
  blank := (false,false,M.blank,N.blank)
  code b := (false,b,M.code b,N.code b)
  distinct h := Bool.false_ne_true (congrArg (fun z : Cell Γ Δ => z.2.1) h)
  nonblank b h := M.nonblank b (congrArg (fun z : Cell Γ Δ => z.2.2.1) h)
  rule := rule M N
  halted := observe M.halted N.halted
  accept := observe M.accept N.accept
  absorbing := absorbing M N

def left : View M (machine M N) where
  pos := Nat.succ
  inject _ _ := Nat.succ.inj
  state q := .inr (.inl q)
  read a := a.2.2.1
  valid i a := a.1 = decide (i = 0)
  halt _ := rfl
  accept _ := rfl
  rule _ i _ h := ⟨rfl,clamp_ok i _ h _,h,rfl⟩

def right : View N (machine M N) where
  pos := Nat.succ
  inject _ _ := Nat.succ.inj
  state q := .inr (.inr q)
  read a := a.2.2.2
  valid i a := a.1 = decide (i = 0)
  halt _ := rfl
  accept _ := rfl
  rule _ i _ h := ⟨rfl,clamp_ok i _ h _,h,rfl⟩

def incoming (x : Word n) := ((machine M N).load x).cells

def prepared (x : Word n) := put (incoming M N x) 1 (marked (incoming M N x 1))

theorem selector (x : Word n) : (incoming M N x 0).2.1 = Lift.stream x 0 := by
  by_cases h : 0 < n
  · have eq : incoming M N x 0 = (machine M N).code (x ⟨0,h⟩) := dite_eq_left h
    exact (congrArg (fun a => a.2.1) eq).trans (Lift.in_word x h).symm
  · have eq : incoming M N x 0 = (machine M N).blank := dite_eq_right h
    exact (congrArg (fun a => a.2.1) eq).trans (show Lift.stream x 0 = false from dite_eq_right h).symm

theorem raw (x : Word n) (i : Nat) : (incoming M N x i).1 = false := by
  by_cases h : i < n
  · have eq : incoming M N x i = (machine M N).code (x ⟨i,h⟩) := dite_eq_left h
    exact congrArg Prod.fst eq
  · have eq : incoming M N x i = (machine M N).blank := dite_eq_right h
    exact congrArg Prod.fst eq

theorem origin (x : Word n) : ∀ i, (prepared M N x (i+1)).1 = decide (i = 0)
  | 0 => congrArg Prod.fst (put_here _ _ _)
  | i+1 =>
    have ne : i+1+1 ≠ 1 := Ne.symm (Nat.ne_of_lt (Nat.succ_lt_succ (Nat.zero_lt_succ _)))
    (congrArg Prod.fst (put_away _ _ ne)).trans (raw M N x _)

theorem data (x : Word n) (i : Nat) :
    (prepared M N x i).2.2 = (incoming M N x i).2.2 := by
  by_cases atOne : i = 1
  · subst i
    rfl
  · exact congrArg (fun a : Cell Γ Δ => a.2.2) (put_away _ _ atOne)

theorem tail_room (i n : Nat) : i+1 < n ↔ i < n.pred := by
  cases n with
  | zero => exact ⟨fun h => False.elim (Nat.not_lt_zero _ h),
      fun h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ => exact ⟨Nat.lt_of_succ_lt_succ,Nat.succ_lt_succ⟩

theorem shifted (x : Word n) (i : Nat) :
    (prepared M N x (i+1)).2.2 = ((M.load (tail x)).cells i,(N.load (tail x)).cells i) := by
  refine (data M N x _).trans ?_
  by_cases h : i+1 < n
  · have lt := (tail_room i n).mp h
    have cell : incoming M N x (i+1) = (machine M N).code (x ⟨i+1,h⟩) := dite_eq_left h
    have l : (M.load (tail x)).cells i = M.code (Lift.stream x (i+1)) := dite_eq_left lt
    have r : (N.load (tail x)).cells i = N.code (Lift.stream x (i+1)) := dite_eq_left lt
    rw [cell,l,r,Lift.in_word x h]
    rfl
  · have outside : ¬i < n.pred := fun low => h ((tail_room i n).mpr low)
    have cell : incoming M N x (i+1) = (machine M N).blank := dite_eq_right h
    have l : (M.load (tail x)).cells i = M.blank := dite_eq_right outside
    have r : (N.load (tail x)).cells i = N.blank := dite_eq_right outside
    rw [cell,l,r]
    rfl

theorem boot (x : Word n) :
    Goes (machine M N) (machine M N).start 0 (incoming M N x)
      (choose M N (Lift.stream x 0)) 1 (prepared M N x) 2 := by
  have one : Goes (machine M N) (machine M N).start 0 (incoming M N x)
      (.inl (some (Lift.stream x 0))) 1 (incoming M N x) 1 :=
    Goes.pass (d := .right) (congrArg (fun u : Bool =>
      Instruction.mk (Sum.inl (some u) : State Q R) (incoming M N x 0) Move.right) (selector M N x))
  exact one.follow (Goes.tick (d := .stay) rfl)

theorem to_left (x : Word n) (bit : Lift.stream x 0 = false) :
    Launch (left M N) x (tail x) 2 := by
  have init := boot M N x
  rw [bit] at init
  exact ⟨prepared M N x,init,fun i => ⟨origin M N x i,congrArg Prod.fst (shifted M N x i)⟩⟩

theorem to_right (x : Word n) (bit : Lift.stream x 0 = true) :
    Launch (right M N) x (tail x) 2 := by
  have init := boot M N x
  rw [bit] at init
  exact ⟨prepared M N x,init,fun i => ⟨origin M N x i,congrArg Prod.snd (shifted M N x i)⟩⟩

theorem pick_p {V W : Family} (hv : InP V) (hw : InP W) : InP (pick V W) := by
  obtain ⟨Q,Γ,A,T,ht,va⟩ := hv
  obtain ⟨R,Δ,B,S,hs,wb⟩ := hw
  refine ⟨_,_,machine A B,_,(Poly.constant 2).add (ht.add hs),?_⟩
  intro n x
  unfold pick
  cases bit : Lift.stream x 0 with
  | false =>
    exact (to_left A B x bit).decides va (Nat.add_le_add_left
      (Nat.le_trans (lengths_increase ht (Nat.pred_le _)) (Nat.le_add_right _ _)) _)
  | true =>
    exact (to_right A B x bit).decides wb (Nat.add_le_add_left
      (Nat.le_trans (lengths_increase hs (Nat.pred_le _)) (Nat.le_add_left _ _)) _)

end PNP.Pure.Tape.Branch.Switch

#print axioms PNP.Pure.Tape.Branch.Switch.all_flags
#print axioms PNP.Pure.Tape.Branch.Switch.clamp_ok
#print axioms PNP.Pure.Tape.Branch.Switch.all_states
#print axioms PNP.Pure.Tape.Branch.Switch.all_symbols
#print axioms PNP.Pure.Tape.Branch.Switch.absorbing
#print axioms PNP.Pure.Tape.Branch.Switch.selector
#print axioms PNP.Pure.Tape.Branch.Switch.raw
#print axioms PNP.Pure.Tape.Branch.Switch.origin
#print axioms PNP.Pure.Tape.Branch.Switch.data
#print axioms PNP.Pure.Tape.Branch.Switch.tail_room
#print axioms PNP.Pure.Tape.Branch.Switch.shifted
#print axioms PNP.Pure.Tape.Branch.Switch.boot
#print axioms PNP.Pure.Tape.Branch.Switch.to_left
#print axioms PNP.Pure.Tape.Branch.Switch.to_right
#print axioms PNP.Pure.Tape.Branch.Switch.pick_p
