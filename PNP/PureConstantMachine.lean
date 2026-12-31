import PNP.PureBranchSwitch

/-!
# Two decisions on one input

The first track simulates M while the second retains the original input
for N. On acceptance the machine stops. On rejection it rewinds to the
permanent origin marker and starts N on the untouched second track.
-/

namespace PNP.Pure.Tape.Constant

open Branch
open Branch.Switch (State Cell leftWrite rightWrite marked)

variable {Q Γ R Δ : Type} {n : Nat} (M : Machine Q Γ) (N : Machine R Δ)

def rule : State Q R → Cell Γ Δ → Instruction (State Q R) (Cell Γ Δ)
  | .inl none, a => ⟨.inr (.inl M.start), marked a, .stay⟩
  | .inl (some true), a => ⟨.inl (some true), a, .stay⟩
  | .inl (some false), a =>
    if a.1 then ⟨.inr (.inr N.start), a, .stay⟩ else ⟨.inl (some false), a, .left⟩
  | .inr (.inl q), a =>
    if M.halted q then ⟨.inl (some (M.accept q)), a, .stay⟩
    else
      let d := M.rule q a.2.2.1
      ⟨.inr (.inl d.next), leftWrite a d.write, d.move⟩
  | .inr (.inr q), a =>
    let d := N.rule q a.2.2.2
    ⟨.inr (.inr d.next), rightWrite a d.write, d.move⟩

def observe (g : R → Bool) : State Q R → Bool
  | .inl none => false
  | .inl (some b) => b
  | .inr (.inl _) => false
  | .inr (.inr q) => g q

theorem absorbing (q : State Q R) (yes : observe N.halted q = true) (a : Cell Γ Δ) :
    rule M N q a = ⟨q, a, .stay⟩ := by
  cases q with
  | inl z =>
    cases z with
    | none => exact nomatch yes
    | some b =>
      cases b with
      | false => exact nomatch yes
      | true => rfl
  | inr running =>
    cases running with
    | inl => exact nomatch yes
    | inr q =>
      exact congrArg (fun d : Instruction R Δ =>
        Instruction.mk (Sum.inr (Sum.inr d.next) : State Q R) (rightWrite a d.write) d.move)
        (N.absorbing q yes a.2.2.2)

def machine : Machine (State Q R) (Cell Γ Δ) :=
  { Switch.machine M N with
    rule := rule M N
    halted := observe N.halted
    accept := observe N.accept
    absorbing := absorbing M N }

def right : View N (machine M N) where
  pos := id
  inject _ _ := id
  state q := .inr (.inr q)
  read a := a.2.2.2
  valid _ _ := True
  halt _ := rfl
  accept _ := rfl
  rule _ _ _ _ := ⟨rfl, rfl, True.intro, rfl⟩

def incoming (x : Word n) := ((machine M N).load x).cells

def paired (x : Word n) (v : Nat → Γ) (i : Nat) : Cell Γ Δ :=
  (decide (i = 0), Lift.stream x i, v i, (N.load x).cells i)

theorem paired_tracks (x : Word n) (v : Nat → Γ) :
    Tracks (right M N) (paired N x v) (N.load x).cells := fun _ => ⟨True.intro, rfl⟩

theorem initial (x : Word n) (i : Nat) :
    incoming M N x i = (false, Lift.stream x i, (M.load x).cells i, (N.load x).cells i) := by
  cases Nat.lt_or_ge i n with
  | inl h =>
    have a : incoming M N x i = (machine M N).code (x ⟨i,h⟩) := dite_eq_left h
    have b : (M.load x).cells i = M.code (x ⟨i,h⟩) := dite_eq_left h
    have c : (N.load x).cells i = N.code (x ⟨i,h⟩) := dite_eq_left h
    rw [a, b, c, Lift.in_word x h]
    rfl
  | inr e =>
    have h := Nat.not_lt_of_ge e
    have a : incoming M N x i = (machine M N).blank := dite_eq_right h
    have b : (M.load x).cells i = M.blank := dite_eq_right h
    have c : (N.load x).cells i = N.blank := dite_eq_right h
    have d : Lift.stream x i = false := dite_eq_right h
    rw [a, b, c, d]
    rfl

theorem boot (x : Word n) :
    Goes (machine M N) (machine M N).start 0 (incoming M N x)
      (.inr (.inl M.start)) 0 (paired N x (M.load x).cells) 1 := by
  let a := incoming M N x
  have run : Goes (machine M N) (machine M N).start 0 a
      (.inr (.inl M.start)) 0 (put a 0 (marked (a 0))) 1 :=
    Goes.tick (d := .stay) rfl
  apply run.change
  intro i
  unfold a
  cases i with
  | zero =>
    rw [put_here, initial M N x 0]
    rfl
  | succ i =>
    rw [put_away _ _ (Nat.ne_of_gt (Nat.zero_lt_succ i)), initial M N x i.succ]
    rfl

theorem home (x : Word n) (v : Nat → Γ) (i : Nat) :
    Goes (machine M N) (.inl (some false)) i (paired N x v)
      (.inr (.inr N.start)) 0 (paired N x v) (i+1) := by
  have walk : Goes (machine M N) (.inl (some false)) i (paired N x v)
      (.inl (some false)) 0 (paired N x v) i := by
    apply Goes.left _ _ _ (Nat.zero_le _)
    intro j positive _
    cases j with
    | zero => exact (Nat.not_lt_zero _ positive).elim
    | succ => rfl
  exact walk.follow (Goes.pass (d := .stay) rfl)

end PNP.Pure.Tape.Constant

#print axioms PNP.Pure.Tape.Constant.absorbing
#print axioms PNP.Pure.Tape.Constant.paired_tracks
#print axioms PNP.Pure.Tape.Constant.initial
#print axioms PNP.Pure.Tape.Constant.boot
#print axioms PNP.Pure.Tape.Constant.home
