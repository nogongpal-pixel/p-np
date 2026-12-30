import PNP.PureIndexTable

/-!
# Pointwise simulation of the coded machine

The decoded control acts on natural numbers. Valid descriptions follow
their source machines exactly, one transition at a time. For arbitrary
descriptions, pointwise agreement on the input always suffices for
agreement on the output, even if no legal machine has that description.
-/

namespace PNP.Pure.Tape.Index

variable {Q Γ : Type} {n : Nat}

def loadTape (start : Q) (blank : Γ) (code : Bool → Γ) (x : Word n) : Config Q Γ :=
  ⟨start,0,fun i => if h : i < n then code (x ⟨i,h⟩) else blank⟩

def tick (rule : Q → Γ → Instruction Q Γ) (c : Config Q Γ) : Config Q Γ :=
  let r := rule c.state (c.cells c.head)
  ⟨r.next,advance c.head r.move,fun i => if i = c.head then r.write else c.cells i⟩

def Description.after (d : Description) (x : Word n) : Nat → Config Nat Nat
  | 0 => loadTape d.start d.blank d.code x
  | t+1 => tick d.rule (after d x t)

def Description.result (d : Description) (x : Word n) (t : Nat) :=
  d.accept (d.after x t).state

def Description.stopped (d : Description) (x : Word n) (t : Nat) :=
  d.halted (d.after x t).state

def Matches (f : Q → Nat) (g : Γ → Nat) (c : Config Q Γ) (z : Config Nat Nat) :=
  z.state = f c.state ∧ z.head = c.head ∧ ∀ i, z.cells i = g (c.cells i)

variable {f : Q → Nat} {g : Γ → Nat} {x y : Word n}

theorem load_matches (d : Description) {start : Q} {blank : Γ} {code : Bool → Γ}
    (initial : d.start = f start) (empty : d.blank = g blank)
    (letters : ∀ b, d.code b = g (code b)) (same : Same y x) :
    Matches f g (loadTape start blank code x) (d.after y 0) :=
  ⟨initial, rfl, fun i =>
    match Nat.decLt i n with
    | .isTrue h =>
      have dst : (d.after y 0).cells i = d.code (y ⟨i,h⟩) := dite_eq_left h
      have src : (loadTape start blank code x).cells i = code (x ⟨i,h⟩) := dite_eq_left h
      dst.trans <| (congrArg d.code (same _)).trans <|
        (letters _).trans (congrArg g src.symm)
    | .isFalse h =>
      have dst : (d.after y 0).cells i = d.blank := dite_eq_right h
      have src : (loadTape start blank code x).cells i = blank := dite_eq_right h
      dst.trans (empty.trans (congrArg g src.symm))⟩

theorem write_matches {atCell j : Nat} {a w : Γ} {u v : Nat}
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

theorem tick_matches {c : Config Q Γ} {z : Config Nat Nat}
    (d : Description) (rule : Q → Γ → Instruction Q Γ)
    (table_ok : ∀ q a, d.rule (f q) (g a) =
      ⟨f (rule q a).next,g (rule q a).write,(rule q a).move⟩)
    (h : Matches f g c z) : Matches f g (tick rule c) (tick d.rule z) :=
  let r := rule c.state (c.cells c.head)
  have scanned : z.cells z.head = g (c.cells c.head) :=
    (congrArg z.cells h.2.1).trans (h.2.2 _)
  have act : d.rule z.state (z.cells z.head) = ⟨f r.next,g r.write,r.move⟩ :=
    (congr (congrArg d.rule h.1) scanned).trans (table_ok _ _)
  ⟨congrArg Instruction.next act,
    congr (congrArg advance h.2.1) (congrArg Instruction.move act),
    fun i => write_matches (g := g) (w := r.write) h.2.1
      (congrArg Instruction.write act) (h.2.2 i) i⟩

theorem after_same (d : Description) (h : Same x y) :
    ∀ t, Matches id id (d.after y t) (d.after x t)
  | 0 => load_matches (f := id) (g := id) (code := d.code) d rfl rfl (fun _ => rfl) h
  | t+1 => tick_matches d d.rule (fun _ _ => rfl) (after_same d h t)

theorem result_same (d : Description) (h : Same x y) (t : Nat) :
    d.result x t = d.result y t :=
  congrArg d.accept (after_same d h t).1

variable (M : Machine Q Γ)

theorem run_matches (x : Word n) :
    ∀ t, Matches (stateIndex M) (symbolIndex M) (M.after x t) ((describe M).after x t)
  | 0 => load_matches (f := stateIndex M) (g := symbolIndex M)
      (start := M.start) (blank := M.blank) (code := M.code)
      (describe M) rfl rfl (code_ok M) (fun _ => rfl)
  | t+1 => tick_matches (describe M) M.rule (rule_ok M) (run_matches x t)

theorem result_ok (x : Word n) (t : Nat) :
    (describe M).result x t = M.result x t :=
  (congrArg (describe M).accept (run_matches M x t).1).trans (accept_ok M _)

theorem stopped_ok (x : Word n) (t : Nat) :
    (describe M).stopped x t = M.halted (M.after x t).state :=
  (congrArg (describe M).halted (run_matches M x t).1).trans (halted_ok M _)

end PNP.Pure.Tape.Index

#print axioms PNP.Pure.Tape.Index.load_matches
#print axioms PNP.Pure.Tape.Index.write_matches
#print axioms PNP.Pure.Tape.Index.tick_matches
#print axioms PNP.Pure.Tape.Index.after_same
#print axioms PNP.Pure.Tape.Index.result_same
#print axioms PNP.Pure.Tape.Index.run_matches
#print axioms PNP.Pure.Tape.Index.result_ok
#print axioms PNP.Pure.Tape.Index.stopped_ok
