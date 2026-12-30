import PNP.PureRosterAddresses

/-!
# Preserving all finite runs

A renaming preserves the initial configuration and one step whenever
the two transition rules agree on its image. Use pointwise equalities
for cells. The conclusion compares the two flags at every time, including
times before a halt and computations that never halt.
-/

namespace PNP.Pure.Tape.Roster

variable {Q Γ S Δ : Type} {C n : Nat}

def Related (f : Q → S) (g : Γ → Δ) (c : Config Q Γ) (z : Config S Δ) :=
  z.state = f c.state ∧ z.head = c.head ∧ ∀ i, z.cells i = g (c.cells i)

variable {f : Q → S} {g : Γ → Δ}

theorem related_load (M : Machine Q Γ) (N : Machine S Δ)
    (start : N.start = f M.start) (empty : N.blank = g M.blank)
    (letters : ∀ b, N.code b = g (M.code b)) (x : Word n) :
    Related f g (M.load x) (N.load x) :=
  ⟨start, rfl, fun i =>
    match Nat.decLt i n with
    | .isTrue h =>
      have dst : (N.load x).cells i = N.code (x ⟨i,h⟩) := dite_eq_left h
      have src : (M.load x).cells i = M.code (x ⟨i,h⟩) := dite_eq_left h
      dst.trans <| (letters _).trans (congrArg g src.symm)
    | .isFalse h =>
      have dst : (N.load x).cells i = N.blank := dite_eq_right h
      have src : (M.load x).cells i = M.blank := dite_eq_right h
      dst.trans (empty.trans (congrArg g src.symm))⟩

theorem related_write {atCell j : Nat} {a w : Γ} {u v : Δ}
    (heads : j = atCell) (write : v = g w) (old : u = g a) (i : Nat) :
    (if i = j then v else u) = g (if i = atCell then w else a) :=
  (congrArg (fun k => if i = k then v else u) heads).trans <|
    match Nat.decEq i atCell with
    | .isTrue eq =>
      have saved : (if i = atCell then w else a) = w := ite_eq_left eq
      (ite_eq_left eq).trans (write.trans (congrArg g saved.symm))
    | .isFalse ne =>
      have saved : (if i = atCell then w else a) = a := ite_eq_right ne
      (ite_eq_right ne).trans (old.trans (congrArg g saved.symm))

theorem related_step (M : Machine Q Γ) (N : Machine S Δ)
    (rule : ∀ q a, N.rule (f q) (g a) = rename f g (M.rule q a))
    {c : Config Q Γ} {z : Config S Δ} (h : Related f g c z) :
    Related f g (M.step c) (N.step z) :=
  let r := M.rule c.state (c.cells c.head)
  have scanned : z.cells z.head = g (c.cells c.head) :=
    (congrArg z.cells h.2.1).trans (h.2.2 _)
  have act : N.rule z.state (z.cells z.head) = rename f g r :=
    (congr (congrArg N.rule h.1) scanned).trans (rule _ _)
  ⟨congrArg Instruction.next act,
    congr (congrArg advance h.2.1) (congrArg Instruction.move act),
    fun i => related_write (g := g) (w := r.write) h.2.1
      (congrArg Instruction.write act) (h.2.2 i) i⟩

variable (M : Machine Q Γ) (hs : M.states.length ≤ C) (ha : M.symbols.length ≤ C)

theorem copy_run (x : Word n) :
    ∀ t, Related (stateOf M hs) (symbolOf M ha)
      (M.after x t) ((copied M hs ha).after x t)
  | 0 => related_load (f := stateOf M hs) (g := symbolOf M ha)
      M (copied M hs ha) rfl rfl (copy_letter M hs ha) x
  | t+1 => related_step M (copied M hs ha) (copy_rule M hs ha) (copy_run x t)

theorem copy_flags (x : Word n) (t : Nat) :
    (copied M hs ha).halted ((copied M hs ha).after x t).state = M.halted (M.after x t).state ∧
    (copied M hs ha).result x t = M.result x t :=
  have eq := (copy_run M hs ha x t).1
  ⟨(congrArg (copied M hs ha).halted eq).trans (copy_stop M hs ha _),
    (congrArg (copied M hs ha).accept eq).trans (copy_accept M hs ha _)⟩

end PNP.Pure.Tape.Roster

#print axioms PNP.Pure.Tape.Roster.related_load
#print axioms PNP.Pure.Tape.Roster.related_write
#print axioms PNP.Pure.Tape.Roster.related_step
#print axioms PNP.Pure.Tape.Roster.copy_run
#print axioms PNP.Pure.Tape.Roster.copy_flags
