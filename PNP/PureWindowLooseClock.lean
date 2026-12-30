import PNP.PureWindowLooseReader

/-!
# Finite control at the exact clock n+1

As long as every step moves right, the last state and input bit
determine the current state and the symbol on the previous square.
At the first stay or left move on an input bit, the next state after
one further step is independent of the unread suffix. On the shortest
prefix ending in that bit this state must be halted. Absorption then
fixes the answer on all extensions. The finite reader therefore needs
at most twice the state count plus three, regardless of alphabet size.
-/

namespace PNP.Pure.Tape.Window.Loose

abbrev Trail (Q : Type) := Option (Q × Bool)
abbrev Status (Q : Type) := Sum (Trail Q) Bool

variable {Q Γ : Type} {n t b k : Nat} (M : Machine Q Γ)

def current : Trail Q → Q
  | none => M.start
  | some (q,v) => (M.rule q (M.code v)).next

def previous (a : Γ) : Trail Q → Γ
  | none => a
  | some (q,v) => (M.rule q (M.code v)).write

def action (r : Trail Q) (v : Bool) := M.rule (current M r) (M.code v)

def forward : Move → Bool
  | .right => true
  | .stay | .left => false

def second (r : Trail Q) (a : Γ) : Move → Γ
  | .left => previous M a r
  | .stay | .right => a

def delayed (r : Trail Q) (v : Bool) :=
  let op := action M r v
  (M.rule op.next (second M r op.write op.move)).next

def consume : Status Q → Bool → Status Q
  | .inl r, v =>
    if forward (action M r v).move then .inl (some (current M r,v))
    else .inr (M.accept (delayed M r v))
  | .inr u, _ => .inr u

def finish : Status Q → Bool
  | .inl r => M.accept (M.rule (current M r) M.blank).next
  | .inr u => u

def recorded (v : Bool) (q : Q) : Status Q := .inl (some (q,v))

def automaton : Reader (Status Q) where
  states := .inr false :: .inr true :: .inl none ::
    (M.states.map (recorded false) ++ M.states.map (recorded true))
  all
    | .inr false => .head _
    | .inr true => .tail _ (.head _)
    | .inl none => .tail _ (.tail _ (.head _))
    | .inl (some (q,false)) =>
      .tail _ (.tail _ (.tail _ (List.mem_append_left _ (mapped_mem _ (M.allStates q)))))
    | .inl (some (q,true)) =>
      .tail _ (.tail _ (.tail _ (List.mem_append_right _ (mapped_mem _ (M.allStates q)))))
  eq := letI := M.stateEq; inferInstance
  first := .inl none
  next := consume M
  out := finish M

def capacity (k : Nat) := k+k+3

theorem automaton_size : (automaton M).states.length = capacity M.states.length :=
  congrArg (fun j => j+3) ((append_size (M.states.map (recorded false))
    (M.states.map (recorded true))).trans (add_eq (mapped_length _ _) (mapped_length _ _)))

def writeAt (cells : Nat → Γ) (j : Nat) (a : Γ) (i : Nat) :=
  if i = j then a else cells i

def Aligned (x : Word n) (t : Nat) (r : Trail Q) :=
  let z := M.after x t
  z.state = current M r ∧ z.head = t ∧
    (∀ a, writeAt z.cells t a t.pred = previous M a r) ∧
    ∀ j, t ≤ j → z.cells j = (M.load x).cells j

variable {M} {r : Trail Q} {x : Word n} {v : Bool}

theorem Aligned.scans (h : Aligned M x t r) (lt : t < n) (eq : extendWord x t = v) :
    let z := M.after x t
    M.rule z.state (z.cells z.head) = action M r v :=
  have cell : (M.load x).cells t = M.code (x ⟨t,lt⟩) := dite_eq_left lt
  have letter : x ⟨t,lt⟩ = v := (show extendWord x t = x ⟨t,lt⟩ from dite_eq_left lt).symm.trans eq
  congr (congrArg M.rule h.1) ((congrArg (M.after x t).cells h.2.1).trans
    ((h.2.2.2 t (Nat.le_refl _)).trans (cell.trans (congrArg M.code letter))))

theorem Aligned.next (h : Aligned M x t r) (lt : t < n) (eq : extendWord x t = v)
    (go : forward (action M r v).move = true) :
    Aligned M x (t+1) (some (current M r,v)) := by
  let z := M.after x t
  have right : ∀ d, forward d = true → d = .right
    | .right, _ => rfl
    | .stay, e | .left, e => nomatch e
  have op := h.scans lt eq
  have move := (congrArg Instruction.move op).trans (right _ go)
  refine ⟨congrArg Instruction.next op,congr (congrArg advance h.2.1) move,?_,?_⟩
  · intro a
    have diff : (t+1).pred ≠ t+1 := Nat.ne_of_lt (Nat.lt_succ_self t)
    have saved : (M.after x (t+1)).cells t = (action M r v).write :=
      (ite_eq_left h.2.1.symm).trans (congrArg Instruction.write op)
    exact (ite_eq_right diff).trans saved
  · intro j le
    have ne : j ≠ z.head := fun e =>
      Nat.not_lt_of_ge le (Nat.lt_succ_of_le (Nat.le_of_eq (e.trans h.2.1)))
    exact (ite_eq_right ne).trans (h.2.2.2 j (Nat.le_of_succ_le le))

theorem Aligned.delay (h : Aligned M x t r) (lt : t < n) (eq : extendWord x t = v)
    (miss : ¬forward (action M r v).move = true) :
    (M.after x (t+1+1)).state = delayed M r v := by
  let z := M.after x t
  let op := action M r v
  have rule := h.scans lt eq
  have atHead : (M.after x (t+1)).head = advance t op.move :=
    congr (congrArg advance h.2.1) (congrArg Instruction.move rule)
  have read : ∀ d, ¬forward d = true →
      writeAt z.cells t op.write (advance t d) = second M r op.write d
    | .right, no => False.elim (no rfl)
    | .stay, _ => ite_eq_left rfl
    | .left, _ => h.2.2.1 _
  have cell : (M.after x (t+1)).cells (M.after x (t+1)).head = second M r op.write op.move :=
    (congr (congr (congrArg (writeAt z.cells) h.2.1)
      (congrArg Instruction.write rule)) atHead).trans (read _ miss)
  exact congrArg Instruction.next (congr (congrArg M.rule (congrArg Instruction.next rule)) cell)

theorem Aligned.end_input (h : Aligned M x n r) :
    M.result x (n+1) = finish M (.inl r) :=
  have blank : (M.load x).cells n = M.blank := dite_eq_right (Nat.lt_irrefl _)
  have seen : (M.after x n).cells (M.after x n).head = M.blank :=
    (congrArg (M.after x n).cells h.2.1).trans ((h.2.2.2 n (Nat.le_refl _)).trans blank)
  congrArg M.accept (congrArg Instruction.next (congr (congrArg M.rule h.1) seen))

def Reflects (M : Machine Q Γ) (y : Bits) (t : Nat) (z : Status Q) :=
  ∀ n, t ≤ n → ∀ x : Word n, (∀ i, i < t → extendWord x i = y i) →
    match z with
    | .inl r => Aligned M x t r
    | .inr a => M.halted (M.after x (t+1)).state = true ∧ M.result x (t+1) = a

variable {y : Bits} {z : Status Q}

theorem Reflects.step (h : Reflects M y t z) (stop : Stops M (linear k) b) (small : t < b) :
    Reflects M y (t+1) (consume M z (y t)) := by
  cases z with
  | inr a =>
    intro n le x eq
    have held : M.halted (M.after x (t+1)).state = true ∧ M.result x (t+1) = a :=
      h n (Nat.le_of_succ_le le) x fun _ lt => eq _ (Nat.lt_succ_of_lt lt)
    have stable := M.stable x held.1 (Nat.le_succ _)
    exact ⟨(congrArg M.halted stable).trans held.1,(congrArg M.accept stable).trans held.2⟩
  | inl r =>
    have before : ∀ n, t+1 ≤ n → ∀ x : Word n,
        (∀ i, i < t+1 → extendWord x i = y i) → Aligned M x t r :=
      fun n le x eq => h n (Nat.le_of_succ_le le) x fun _ lt => eq _ (Nat.lt_succ_of_lt lt)
    by_cases go : forward (action M r (y t)).move = true
    · have step : consume M (.inl r) (y t) = .inl (some (current M r,y t)) := ite_eq_left go
      rw [step]
      intro n le x eq
      exact (before n le x eq).next le (eq _ (Nat.lt_succ_self _)) go
    · let q := delayed M r (y t)
      have step : consume M (.inl r) (y t) = .inr (M.accept q) := ite_eq_right go
      have fixed : ∀ n, t+1 ≤ n → ∀ x : Word n,
          (∀ i, i < t+1 → extendWord x i = y i) → (M.after x (t+1+1)).state = q :=
        fun n le x eq => (before n le x eq).delay le (eq _ (Nat.lt_succ_self _)) go
      have initialState := fixed (t+1) (Nat.le_refl _) (initial y _) (initial_agrees y _)
      have halted : M.halted q = true := (congrArg M.halted initialState).symm.trans
        (stop (t+1) small (initial y _))
      rw [step]
      intro n le x eq
      exact ⟨(congrArg M.halted (fixed n le x eq)).trans halted,
        congrArg M.accept (fixed n le x eq)⟩

theorem reflects (stop : Stops M (linear k) b) (y : Bits) (le : t ≤ b) :
    Reflects M y t ((automaton M).walk (automaton M).first y t) := by
  induction t with
  | zero =>
    intro n _ x _
    exact ⟨rfl,rfl,fun _ => rfl,fun _ _ => rfl⟩
  | succ t ih => exact (ih (Nat.le_of_succ_le le)).step stop le

theorem Reflects.finish (h : Reflects M (extendWord x) n z) :
    M.result x (n+1) = finish M z := by
  cases z with
  | inl r =>
    have aligned : Aligned M x n r := h n (Nat.le_refl _) x (fun _ _ => rfl)
    exact aligned.end_input
  | inr a =>
    have ended : M.halted (M.after x (n+1)).state = true ∧ M.result x (n+1) = a :=
      h n (Nat.le_refl _) x (fun _ _ => rfl)
    exact ended.2

theorem finite_reader {F : Family} (fit : NFit (linear k) (fun _ => 0) b F) :
    ∃ (R : Type) (A : Reader R), A.states.length ≤ capacity k ∧ A.Fits F b := by
  obtain ⟨Q,Γ,M,size,stop,ok⟩ := zero_iff.mp fit
  refine ⟨_,automaton M,Nat.le_trans (Nat.le_of_eq (automaton_size M))
    (Nat.add_le_add_right (Nat.add_le_add size.1 size.1) 3),?_⟩
  intro n le x
  exact (ok n le x).trans (bit_congr (reflects stop (extendWord x) le).finish)

end PNP.Pure.Tape.Window.Loose

#print axioms PNP.Pure.Tape.Window.Loose.automaton_size
#print axioms PNP.Pure.Tape.Window.Loose.Aligned.scans
#print axioms PNP.Pure.Tape.Window.Loose.Aligned.next
#print axioms PNP.Pure.Tape.Window.Loose.Aligned.delay
#print axioms PNP.Pure.Tape.Window.Loose.Aligned.end_input
#print axioms PNP.Pure.Tape.Window.Loose.Reflects.step
#print axioms PNP.Pure.Tape.Window.Loose.reflects
#print axioms PNP.Pure.Tape.Window.Loose.Reflects.finish
#print axioms PNP.Pure.Tape.Window.Loose.finite_reader
