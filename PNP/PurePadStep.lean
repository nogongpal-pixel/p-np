import PNP.PurePad

/-!
# Pointwise simulation from arbitrary initial tapes

A prelude can stop after a variable number of steps. The following
statements transfer the subsequent computation and use an absorbing
halt to meet a common time bound. Tape comparisons are pointwise.
-/

namespace PNP.Pure.Tape.Pad.Prefix

variable {Q Γ R Δ : Type} {M : Machine Q Γ} {N : Machine R Δ}
variable {q : Q → R} {read : Δ → Γ} {a : Config R Δ} {b : Config Q Γ}
variable {t u : Nat} {P : Prop}

def Outcome (M : Machine Q Γ) (b : Config Q Γ) (P : Prop) :=
  M.halted b.state = true ∧ (P ↔ M.accept b.state = true)

def Shadow (q : Q → R) (read : Δ → Γ) (a : Config R Δ) (b : Config Q Γ) :=
  a.state = q b.state ∧ a.head = b.head ∧ ∀ i, read (a.cells i) = b.cells i

def Implements (N : Machine R Δ) (M : Machine Q Γ) (q : Q → R) (read : Δ → Γ) :=
  ∀ (s : Q) (d : Δ),
    let i := N.rule (q s) d
    let j := M.rule s (read d)
    i.next = q j.next ∧ i.move = j.move ∧ read i.write = j.write

theorem Shadow.step (rules : Implements N M q read) (h : Shadow q read a b) :
    Shadow q read (N.step a) (M.step b) :=
  have first := congr (congrArg N.rule h.1) (congrArg a.cells h.2.1)
  have second := congrArg (M.rule b.state) (h.2.2 b.head)
  have same := rules b.state (a.cells b.head)
  have next := (congrArg Instruction.next first).trans
    (same.1.trans (congrArg q (congrArg Instruction.next second)))
  have move := (congrArg Instruction.move first).trans
    (same.2.1.trans (congrArg Instruction.move second))
  have write := (congrArg read (congrArg Instruction.write first)).trans
    (same.2.2.trans (congrArg Instruction.write second))
  have moved := congr (congrArg advance h.2.1) move
  ⟨next, moved, fun i =>
    if atHead : i = b.head then
      (congrArg read (show (N.step a).cells i = (N.rule a.state (a.cells a.head)).write
        from ite_eq_left (atHead.trans h.2.1.symm))).trans
        (write.trans (ite_eq_left atHead).symm)
    else
      (congrArg read (show (N.step a).cells i = a.cells i from
        ite_eq_right fun e => atHead (e.trans h.2.1))).trans
        ((h.2.2 i).trans (ite_eq_right atHead).symm)⟩

theorem Shadow.walk (rules : Implements N M q read) (h : Shadow q read a b) :
    ∀ k, Shadow q read (march N a k) (march M b k)
  | 0 => h
  | k+1 => (walk rules h k).step rules

theorem Shadow.outcome (stops : ∀ s, N.halted (q s) = M.halted s)
    (answers : ∀ s, N.accept (q s) = M.accept s)
    (h : Shadow q read a b) (good : Outcome M b P) : Outcome N a P :=
  ⟨(congrArg N.halted h.1).trans ((stops _).trans good.1),
    good.2.trans (bit_congr ((congrArg N.accept h.1).trans (answers _)).symm)⟩

theorem identity_rules (M : Machine Q Γ) : Implements M M id id :=
  fun _ _ => ⟨rfl,rfl,rfl⟩

theorem same_result {a : Config Q Γ} (h : Shadow id id a b)
    (good : Outcome M (march M b t) P) : Outcome M (march M a t) P :=
  (h.walk (identity_rules M) t).outcome (fun _ => rfl) (fun _ => rfl) good

theorem march_add (M : Machine Q Γ) (b : Config Q Γ) (i : Nat) :
    ∀ k, march M b (i+k) = march M (march M b i) k
  | 0 => rfl
  | k+1 => congrArg M.step (march_add M b i k)

theorem march_load (M : Machine Q Γ) {n : Nat} (x : Word n) :
    ∀ k, march M (M.load x) k = M.after x k
  | 0 => rfl
  | k+1 => congrArg M.step (march_load M x k)

theorem stable (stop : M.halted (march M b t).state = true) (later : t ≤ u) :
    (march M b u).state = (march M b t).state :=
  Nat.le.rec (motive := fun j _ => (march M b j).state = (march M b t).state)
    rfl (fun {j} _ ih =>
      let now := march M b j
      have halt := (congrArg M.halted ih).trans stop
      (congrArg Instruction.next (M.absorbing now.state halt (now.cells now.head))).trans ih)
    later

theorem Outcome.delay (good : Outcome M (march M b t) P) (later : t ≤ u) :
    Outcome M (march M b u) P :=
  have eq := stable good.1 later
  ⟨(congrArg M.halted eq).trans good.1,
    good.2.trans (bit_congr (congrArg M.accept eq.symm))⟩

theorem simulate (rules : Implements N M q read)
    (stops : ∀ s, N.halted (q s) = M.halted s)
    (answers : ∀ s, N.accept (q s) = M.accept s)
    {i : Nat} (ready : Shadow q read (march N a i) b) (bound : i ≤ u)
    (good : Outcome M (march M b t) P) : Outcome N (march N a (u+t)) P :=
  have now := (ready.walk rules t).outcome stops answers good
  have first : Outcome N (march N a (i+t)) P :=
    (congrArg (fun z => Outcome N z P) (march_add N a i t)).mpr now
  first.delay (Nat.add_le_add_right bound t)

end PNP.Pure.Tape.Pad.Prefix

#print axioms PNP.Pure.Tape.Pad.Prefix.Shadow.step
#print axioms PNP.Pure.Tape.Pad.Prefix.Shadow.walk
#print axioms PNP.Pure.Tape.Pad.Prefix.Shadow.outcome
#print axioms PNP.Pure.Tape.Pad.Prefix.identity_rules
#print axioms PNP.Pure.Tape.Pad.Prefix.same_result
#print axioms PNP.Pure.Tape.Pad.Prefix.march_add
#print axioms PNP.Pure.Tape.Pad.Prefix.march_load
#print axioms PNP.Pure.Tape.Pad.Prefix.stable
#print axioms PNP.Pure.Tape.Pad.Prefix.Outcome.delay
#print axioms PNP.Pure.Tape.Pad.Prefix.simulate
