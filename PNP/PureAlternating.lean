import PNP.PureVerifier

/-!
# A polynomial-time language with arbitrarily long comparison traces

The deterministic machine scans the initial ones, keeping their parity.
All points on a rising chain pass comparison in the forward direction,
even when the budget is unbounded. This isolates the monotonicity premise.
-/

namespace PNP.Pure.Tape.Alternating

abbrev State := Bool × Bool

abbrev Letter := Option Bool

def rule (q : State) (a : Letter) : Instruction State Letter :=
  if q.1 then ⟨q, a, .stay⟩ else
    match a with
    | some true => ⟨(false,!q.2), a, .right⟩
    | some false => ⟨(true,q.2), a, .stay⟩
    | none => ⟨(true,q.2), a, .stay⟩

def machine : Machine State Letter where
  states := [(false,false), (false,true), (true,false), (true,true)]
  symbols := [none, some false, some true]
  allStates
    | (false,false) => .head _
    | (false,true) => .tail _ (.head _)
    | (true,false) => .tail _ (.tail _ (.head _))
    | (true,true) => .tail _ (.tail _ (.tail _ (.head _)))
  allSymbols
    | none => .head _
    | some false => .tail _ (.head _)
    | some true => .tail _ (.tail _ (.head _))
  stateEq := inferInstance
  symbolEq := inferInstance
  start := (false,false)
  blank := none
  code := some
  distinct := fun h => nomatch h
  nonblank _ h := nomatch h
  rule := rule
  accept := Prod.snd
  halted := Prod.fst
  absorbing _ h _ := ite_eq_left h

def toggle : Nat → Bool
  | 0 => false
  | k+1 => !(toggle k)

theorem even (k : Nat) : toggle (k+k) = false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact (congrArg toggle (twice_step k)).trans (congrArg (fun b => !(!b)) ih)

variable {n k t : Nat} {x : Word n}

def Running (x : Word n) (t : Nat) :=
  (machine.after x t).state = (false,toggle t) ∧ (machine.after x t).head = t ∧
  ∀ j, (machine.after x t).cells j = (machine.load x).cells j

def Done (x : Word n) (t : Nat) := machine.halted (machine.after x t).state = true

theorem start (x : Word n) : Running x 0 := ⟨rfl, rfl, fun _ => rfl⟩

theorem rule_at (h : Running x t) :
    machine.rule (machine.after x t).state
        ((machine.after x t).cells (machine.after x t).head) =
      rule (false,toggle t) ((machine.load x).cells t) :=
  congr (congrArg rule h.1)
    ((congrArg (machine.after x t).cells h.2.1).trans (h.2.2 t))

theorem advance_one (h : Running x t) (one : (machine.load x).cells t = some true) :
    Running x (t+1) :=
  have eq := (rule_at h).trans (congrArg (rule (false,toggle t)) one)
  ⟨congrArg Instruction.next eq,
    congr (congrArg advance h.2.1) (congrArg Instruction.move eq),
    fun j =>
      if e : j = (machine.after x t).head then
        (ite_eq_left e).trans ((congrArg Instruction.write eq).trans
          (one.symm.trans (congrArg (machine.load x).cells (e.trans h.2.1).symm)))
      else (ite_eq_right e).trans (h.2.2 j)⟩

theorem end_of_run (h : Running x t) (stop : (machine.load x).cells t ≠ some true) :
    (machine.after x (t+1)).state = (true,toggle t) :=
  have last : ∀ a, a ≠ some true → (rule (false,toggle t) a).next = (true,toggle t) :=
    fun a =>
      match a with
      | none => fun _ => rfl
      | some false => fun _ => rfl
      | some true => fun bad => False.elim (bad rfl)
  (congrArg Instruction.next (rule_at h)).trans (last _ stop)

theorem stays_done (h : Done x t) (later : t ≤ k) : Done x k :=
  (congrArg machine.halted (machine.stable x h later)).trans h

theorem progress (x : Word n) (t : Nat) : Running x t ∨ Done x t := by
  induction t with
  | zero => exact .inl (start x)
  | succ t ih =>
    exact ih.elim (fun h =>
      if one : (machine.load x).cells t = some true then .inl (advance_one h one)
      else .inr (congrArg Prod.fst (end_of_run h one)))
      (fun h => .inr (stays_done h (Nat.le_succ _)))

theorem halt (x : Word n) : Done x (n+1) :=
  have blank : (machine.load x).cells n = none := dite_eq_right (Nat.lt_irrefl n)
  have stop : (machine.load x).cells n ≠ some true := fun e => nomatch blank.symm.trans e
  (progress x n).elim (fun h => congrArg Prod.fst (end_of_run h stop))
    (fun h => stays_done h (Nat.le_succ _))

def language : Family := fun n x => machine.result x (n+1) = true

theorem linear : InP language :=
  ⟨_, _, machine, _, Poly.variableN.add (.constant 1), fun _ x => ⟨halt x, Iff.rfl⟩⟩

def prefixWord (n k : Nat) : Word n := fun i => decide (i.val < k)

theorem reads (lo : t ≤ k) (hi : k ≤ n) : Running (prefixWord n k) t := by
  induction t with
  | zero => exact start _
  | succ t ih =>
    have lt : t < n := Nat.lt_of_lt_of_le lo hi
    have cell : (machine.load (prefixWord n k)).cells t =
        some (prefixWord n k ⟨t,lt⟩) := dite_eq_left lt
    exact advance_one (ih (Nat.le_of_succ_le lo))
      (cell.trans (congrArg some ((truth (t < k)).mpr lo)))

theorem parity (len : k ≤ n) : machine.result (prefixWord n k) (n+1) = toggle k :=
  have stop : (machine.load (prefixWord n k)).cells k ≠ some true := by
    intro h
    by_cases lt : k < n
    · have cell : (machine.load (prefixWord n k)).cells k =
          some (prefixWord n k ⟨k,lt⟩) := dite_eq_left lt
      exact Nat.lt_irrefl k ((truth (k < k)).mp (Option.some.inj (cell.symm.trans h)))
    · have cell : (machine.load (prefixWord n k)).cells k = none := dite_eq_right lt
      exact nomatch cell.symm.trans h
  have atEnd := end_of_run (reads (Nat.le_refl k) len) stop
  have done : Done (prefixWord n k) (k+1) := congrArg Prod.fst atEnd
  congrArg Prod.snd ((machine.stable _ done (Nat.succ_le_succ len)).trans atEnd)

theorem moves (s n k : Nat) : Within s [prefixWord n k] [prefixWord n (k+1)] 0 :=
  fun g fit => fit.elim fun _ test =>
    Nat.add_le_add_left (bit_le (g (prefixWord n k)) (g (prefixWord n (k+1)))
      (test.2.increasing (fun _ yes => (truth _).mpr
        (Nat.lt_succ_of_lt ((truth _).mp yes))))) 0

theorem one {U : Type} {u : U} {p : U → Prop} (h : p u) : ∀ v ∈ [u], p v :=
  fun _ mem => by
    cases mem with
    | head => exact h
    | tail _ bad => exact nomatch bad

theorem alternates (s n k : Nat) (h : k+k ≤ n) :
    Trace s (language n) [prefixWord n 0] [prefixWord n (k+k)] k 0 := by
  induction k with
  | zero => exact .start
  | succ k ih =>
    have bound : k+k+1+1 ≤ n := (twice_step k) ▸ h
    have first := Nat.le_of_succ_le bound
    have up : language n (prefixWord n (k+k+1)) :=
      (parity first).trans (congrArg Bool.not (even k))
    have down : ¬language n (prefixWord n (k+k+1+1)) :=
      fun yes => Bool.noConfusion
        (yes.symm.trans ((parity bound).trans (congrArg (fun b => !(!b)) (even k))))
    have prev := (ih (Nat.le_of_succ_le first)).move (moves _ _ _)
    have last := prev.drop (moves _ _ _) (one up) (one (p := fun x => ¬language n x) down)
    exact (twice_step k).symm ▸ last

theorem long : Long language :=
  ⟨2, fun exponent start =>
    let k := start+1
    have lt : k+k < k*(2+1) :=
      have eq := (Nat.mul_succ k 2).trans (congrArg (fun j => j + k) (Nat.mul_two k))
      Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_right (Nat.zero_lt_succ start)) eq.symm
    ⟨k+k, Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _),
      _, _, k, 0, alternates ((k+k)^exponent) _ k (Nat.le_refl _), Nat.zero_lt_succ _, lt⟩⟩

theorem counterexample :
    ∃ F : Family, InP F ∧ InNP F ∧ Long F ∧ ¬ (∀ n, Increasing (F n)) :=
  ⟨language, linear, p_subset_np linear, long, fun h => excludes_p h long linear⟩

end PNP.Pure.Tape.Alternating

#print axioms PNP.Pure.Tape.Alternating.linear
#print axioms PNP.Pure.Tape.Alternating.parity
#print axioms PNP.Pure.Tape.Alternating.alternates
#print axioms PNP.Pure.Tape.Alternating.long
#print axioms PNP.Pure.Tape.Alternating.counterexample
