import PNP.PureUniform

/-!
# Finite agreement for every length-only Boolean target

The transition table for bound b uses just T(0), ..., T(b).
A single overflow state continues the scan to the first blank, so that
even rejected long words halt for the first time at the common clock n+1.
The state bound depends on b. The result does not give one deciding
machine for the unrestricted family.
-/

namespace PNP.Pure.Tape.Uniform.Prefix

abbrev Counter (b : Nat) := Option (Fin (b+1))
abbrev State (b : Nat) := Sum (Counter b) Bool
abbrev Letter := Option Bool

variable {b n t : Nat} {T U : Nat → Bool}

def language (T : Nat → Bool) : Family := fun n _ => T n = true

def truncated (T : Nat → Bool) (b n : Nat) := if n ≤ b then T n else false

def countAt (b t : Nat) : Counter b :=
  if h : t ≤ b then some ⟨t,Nat.lt_succ_of_le h⟩ else none

def next : Counter b → Counter b
  | none => none
  | some i => countAt b (i.val+1)

def read (T : Nat → Bool) : Counter b → Bool
  | none => false
  | some i => T i.val

def tick (T : Nat → Bool) : State b → Letter → Instruction (State b) Letter
  | .inl r, none => ⟨.inr (read T r),none,.stay⟩
  | .inl r, some a => ⟨.inl (next r),some a,.right⟩
  | .inr z, a => ⟨.inr z,a,.stay⟩

def scanning (i : Fin (b+1)) : State b := .inl (some i)

def machine (T : Nat → Bool) (b : Nat) : Machine (State b) Letter where
  states := .inr false :: .inr true :: .inl none :: (positions (b+1)).map scanning
  symbols := [none,some false,some true]
  allStates
    | .inr false => .head _
    | .inr true => .tail _ (.head _)
    | .inl none => .tail _ (.tail _ (.head _))
    | .inl (some i) =>
        .tail _ (.tail _ (.tail _ (mapped_mem scanning (positions_all _ i))))
  allSymbols
    | none => .head _
    | some false => .tail _ (.head _)
    | some true => .tail _ (.tail _ (.head _))
  stateEq := inferInstance
  symbolEq := inferInstance
  start := .inl (countAt b 0)
  blank := none
  code := some
  distinct h := nomatch h
  nonblank _ h := nomatch h
  rule := tick T
  accept
    | .inl _ => false
    | .inr answer => answer
  halted
    | .inl _ => false
    | .inr _ => true
  absorbing
    | .inl _, h, _ => nomatch h
    | .inr _, _, _ => rfl

theorem state_count (T : Nat → Bool) (b : Nat) : (machine T b).states.length = b+4 :=
  congrArg (fun k => k+3) ((mapped_length scanning (positions (b+1))).trans (positions_length _))

theorem symbol_count (T : Nat → Bool) (b : Nat) : (machine T b).symbols.length = 3 := rfl

theorem table_agrees (same : ∀ k, k ≤ b → T k = U k) :
    ∀ q a, (machine T b).rule q a = (machine U b).rule q a
  | .inl (some i), none =>
      congrArg (fun z => (⟨.inr z,none,.stay⟩ : Instruction (State b) Letter))
        (same i.val (Nat.le_of_lt_succ i.isLt))
  | .inl none, none => rfl
  | .inl _, some _ => rfl
  | .inr _, _ => rfl

theorem next_count (b t : Nat) : next (countAt b t) = countAt b (t+1) :=
  if h : t ≤ b then
    congrArg next (show countAt b t = some ⟨t,Nat.lt_succ_of_le h⟩ from dite_eq_left h)
  else
    (congrArg next (show countAt b t = none from dite_eq_right h)).trans
      (show countAt b (t+1) = none from dite_eq_right (fun e => h (Nat.le_of_succ_le e))).symm

theorem read_count (T : Nat → Bool) (b n : Nat) :
    read T (countAt b n) = truncated T b n :=
  if h : n ≤ b then
    (congrArg (read T) (show countAt b n = some ⟨n,Nat.lt_succ_of_le h⟩ from
      dite_eq_left h)).trans (show truncated T b n = T n from ite_eq_left h).symm
  else
    (congrArg (read T) (show countAt b n = none from dite_eq_right h)).trans
      (show truncated T b n = false from ite_eq_right h).symm

def Live (T : Nat → Bool) (b : Nat) (x : Word n) (t : Nat) :=
  let z := (machine T b).after x t
  z.state = .inl (countAt b t) ∧ z.head = t ∧
    ∀ j, t ≤ j → z.cells j = ((machine T b).load x).cells j

variable {x : Word n}

theorem rule_at {a : Letter} (h : Live T b x t) (letter : ((machine T b).load x).cells t = a) :
    (machine T b).rule ((machine T b).after x t).state
      (((machine T b).after x t).cells ((machine T b).after x t).head) =
      tick T (.inl (countAt b t)) a :=
  congr (congrArg (tick T) h.1) ((congrArg ((machine T b).after x t).cells h.2.1).trans
    ((h.2.2 t (Nat.le_refl _)).trans letter))

theorem forward (h : Live T b x t) (lt : t < n) : Live T b x (t+1) :=
  let z := (machine T b).after x t
  have cell : ((machine T b).load x).cells t = some (x ⟨t,lt⟩) := dite_eq_left lt
  have eq := rule_at h cell
  ⟨(congrArg Instruction.next eq).trans (congrArg Sum.inl (next_count b t)),
    congr (congrArg advance h.2.1) (congrArg Instruction.move eq),
    fun j le => (ite_eq_right (show j ≠ z.head from fun e =>
      Nat.not_lt_of_ge le (Nat.lt_succ_of_le (Nat.le_of_eq (e.trans h.2.1))))).trans
        (h.2.2 j (Nat.le_of_succ_le le))⟩

theorem run (T : Nat → Bool) (b : Nat) (x : Word n) (le : t ≤ n) : Live T b x t :=
  Nat.rec (motive := fun k => k ≤ n → Live T b x k)
    (fun _ => ⟨rfl,rfl,fun _ _ => rfl⟩)
    (fun _ ih e => forward (ih (Nat.le_of_succ_le e)) e) t le

theorem final_state (T : Nat → Bool) (b : Nat) (x : Word n) :
    ((machine T b).after x (n+1)).state = .inr (truncated T b n) :=
  have blank : ((machine T b).load x).cells n = none := dite_eq_right (Nat.lt_irrefl n)
  have eq := rule_at (run T b x (Nat.le_refl _)) blank
  (congrArg Instruction.next eq).trans (congrArg Sum.inr (read_count T b n))

theorem exact_time (T : Nat → Bool) (b : Nat) (x : Word n) :
    (∀ t, t < n+1 → (machine T b).halted ((machine T b).after x t).state = false) ∧
    (machine T b).halted ((machine T b).after x (n+1)).state = true :=
  ⟨fun _ lt => congrArg (machine T b).halted (run T b x (Nat.le_of_lt_succ lt)).1,
    congrArg (machine T b).halted (final_state T b x)⟩

theorem result (T : Nat → Bool) (b : Nat) (x : Word n) :
    (machine T b).result x (n+1) = truncated T b n :=
  congrArg (machine T b).accept (final_state T b x)

theorem agrees (T : Nat → Bool) (le : n ≤ b) (x : Word n) :
    (machine T b).result x (n+1) = T n :=
  (result T b x).trans (ite_eq_left le)

theorem rejects (T : Nat → Bool) (lt : b < n) (x : Word n) :
    (machine T b).result x (n+1) = false :=
  (result T b x).trans (ite_eq_right (Nat.not_le_of_lt lt))

theorem decides (T : Nat → Bool) (b : Nat) :
    (machine T b).Decides (fun n => n+1) (language (truncated T b)) :=
  fun _ x => ⟨(exact_time T b x).2,bit_congr (result T b x).symm⟩

theorem in_p (T : Nat → Bool) (b : Nat) : InP (language (truncated T b)) :=
  ⟨_,_,machine T b,_,Poly.variableN.add (.constant 1),decides T b⟩

theorem free (T : Nat → Bool) (n : Nat) :
    ∃ p : Program (Fin n), p.size = 0 ∧ Solves p (language T n) :=
  ⟨.const (T n) (.output none),rfl,fun _ => Iff.rfl⟩

theorem small (T : Nat → Bool) : Small (language T) :=
  ⟨_,Poly.constant 0,fun n =>
    (free T n).elim fun p h => ⟨p,Nat.le_of_eq h.1,h.2⟩⟩

def trial (T : Nat → Bool) (b : Nat) : Trial :=
  ⟨_,_,machine T b,_,Poly.variableN.add (.constant 1)⟩

theorem passes (T : Nat → Bool) (b : Nat) : ¬Fails (language T) (trial T b) b :=
  fun bad => bad.elim
    (fun stuck => stuck.elim fun _ w => w.elim fun z h => h.2 (exact_time T b z).2)
    (fun clash => clash.elim fun _ w => w.elim fun _ u => u.elim fun a v =>
      v.elim fun d h =>
        h.2.2.2.1 ((agrees T h.2.1 d).symm.trans
          ((congrArg (machine T b).accept h.2.2.2.2).symm.trans
            ((agrees T h.1 a).trans h.2.2.1))))

theorem state_bound (T : Nat → Bool) (b : Nat) :
    (machine T b).states.length ≤ 4*(b+1) :=
  Nat.le_trans (Nat.le_of_eq (state_count T b))
    (Nat.add_le_add_right (Nat.le_mul_of_pos_left b (Nat.zero_lt_succ 3)) 4)

theorem absent {A : Type} {l : List A} {a d : A} (ne : a ≠ d)
    (rest : ∀ z ∈ l, a ≠ z) : ∀ z ∈ d :: l, a ≠ z :=
  fun _ m => match m with
    | .head _ => ne
    | .tail _ h => rest _ h

theorem state_unique (T : Nat → Bool) (b : Nat) : (machine T b).states.Nodup :=
  have free_of_terminal : ∀ (z : Bool) (q : State b), q ∈ (positions (b+1)).map scanning →
      Sum.inr z ≠ q :=
    fun _ _ h e => (map_back scanning _ h).elim fun _ w => nomatch e.trans w.2.symm
  have no_overflow : ∀ (q : State b), q ∈ (positions (b+1)).map scanning → Sum.inl none ≠ q :=
    fun _ h e => (map_back scanning _ h).elim fun _ w => nomatch e.trans w.2.symm
  have terminal_not_overflow : ∀ z, (Sum.inr z : State b) ≠ .inl none :=
    fun _ e => nomatch e
  have terminal_diff : (Sum.inr false : State b) ≠ .inr true := fun e => nomatch e
  .cons (absent terminal_diff (absent (terminal_not_overflow _) (free_of_terminal _)))
    (.cons (absent (terminal_not_overflow _) (free_of_terminal _))
      (.cons no_overflow (mapped_unique scanning
        (fun _ _ e => Option.some.inj (Sum.inl.inj e)) (positions_unique _))))

theorem finite_agreement (T : Nat → Bool) (b : Nat) :
    ∃ M : Machine (State b) Letter, M.states.length = b+4 ∧ M.symbols.length = 3 ∧
      M.Decides (fun n => n+1) (language (truncated T b)) ∧
      ∀ n, ∀ x : Word n,
        (∀ t, t < n+1 → M.halted (M.after x t).state = false) ∧
        (n ≤ b → M.result x (n+1) = T n) ∧
        (b < n → M.result x (n+1) = false) :=
  ⟨machine T b,state_count _ _,symbol_count _ _,decides _ _,fun _ x =>
    ⟨(exact_time _ _ x).1, fun le => agrees T le x, fun lt => rejects T lt x⟩⟩

theorem symbol_unique (T : Nat → Bool) (b : Nat) : (machine T b).symbols.Nodup :=
  have blank : ∀ v, (none : Letter) ≠ some v := fun _ h => nomatch h
  have bits : (some false : Letter) ≠ some true := fun e => nomatch e
  .cons (absent (blank _) (absent (blank _) (fun _ m => nomatch m)))
    (.cons (absent bits (fun _ m => nomatch m)) (.cons (fun _ m => nomatch m) .nil))

/-- The trial may depend on the tested prefix. Its clock and alphabet do not. -/
theorem local_trial (T : Nat → Bool) (b : Nat) :
    ∃ u : Trial, u.machine.states.length = b+4 ∧ u.machine.symbols.length = 3 ∧
      (∀ n, u.time n = n+1) ∧ Stops u.machine u.time ∧ ¬Fails (language T) u b :=
  ⟨trial T b,state_count T b,symbol_count T b,fun _ => rfl,
   fun _ x => (exact_time T b x).2,passes T b⟩

end PNP.Pure.Tape.Uniform.Prefix

#print axioms PNP.Pure.Tape.Uniform.Prefix.state_count
#print axioms PNP.Pure.Tape.Uniform.Prefix.symbol_count
#print axioms PNP.Pure.Tape.Uniform.Prefix.table_agrees
#print axioms PNP.Pure.Tape.Uniform.Prefix.next_count
#print axioms PNP.Pure.Tape.Uniform.Prefix.read_count
#print axioms PNP.Pure.Tape.Uniform.Prefix.rule_at
#print axioms PNP.Pure.Tape.Uniform.Prefix.forward
#print axioms PNP.Pure.Tape.Uniform.Prefix.run
#print axioms PNP.Pure.Tape.Uniform.Prefix.final_state
#print axioms PNP.Pure.Tape.Uniform.Prefix.exact_time
#print axioms PNP.Pure.Tape.Uniform.Prefix.result
#print axioms PNP.Pure.Tape.Uniform.Prefix.agrees
#print axioms PNP.Pure.Tape.Uniform.Prefix.rejects
#print axioms PNP.Pure.Tape.Uniform.Prefix.decides
#print axioms PNP.Pure.Tape.Uniform.Prefix.in_p
#print axioms PNP.Pure.Tape.Uniform.Prefix.free
#print axioms PNP.Pure.Tape.Uniform.Prefix.small
#print axioms PNP.Pure.Tape.Uniform.Prefix.passes
#print axioms PNP.Pure.Tape.Uniform.Prefix.state_bound
#print axioms PNP.Pure.Tape.Uniform.Prefix.absent
#print axioms PNP.Pure.Tape.Uniform.Prefix.state_unique
#print axioms PNP.Pure.Tape.Uniform.Prefix.finite_agreement
#print axioms PNP.Pure.Tape.Uniform.Prefix.symbol_unique
#print axioms PNP.Pure.Tape.Uniform.Prefix.local_trial
