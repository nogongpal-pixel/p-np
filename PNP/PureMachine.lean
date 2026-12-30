import PNP.PureProgram

/-!
# A deterministic one-tape model

The tape is indexed by natural numbers. Left at zero stays at zero.
A finite table, fixed independently of the input length, reads the current
state and scanned symbol. A clock gives the time of the decision.
-/

namespace PNP.Pure.Tape

abbrev Word (n : Nat) := Input (Fin n)

inductive Move
  | left | stay | right

def advance (i : Nat) : Move → Nat
  | .left => i.pred
  | .stay => i
  | .right => i+1

theorem advance_le (i : Nat) (d : Move) : advance i d ≤ i+1 :=
  match d with
  | .left => Nat.le_trans (Nat.pred_le _) (Nat.le_succ _)
  | .stay => Nat.le_succ _
  | .right => Nat.le_refl _

structure Instruction (Q Γ : Type) where
  next : Q
  write : Γ
  move : Move

structure Machine (Q Γ : Type) where
  states : List Q
  symbols : List Γ
  allStates : ∀ q, q ∈ states
  allSymbols : ∀ a, a ∈ symbols
  stateEq : DecidableEq Q
  symbolEq : DecidableEq Γ
  start : Q
  blank : Γ
  code : Bool → Γ
  distinct : code false ≠ code true
  nonblank : ∀ b, code b ≠ blank
  rule : Q → Γ → Instruction Q Γ
  accept : Q → Bool
  halted : Q → Bool
  absorbing : ∀ q, halted q = true → ∀ a, rule q a = ⟨q, a, .stay⟩

structure Config (Q Γ : Type) where
  state : Q
  head : Nat
  cells : Nat → Γ

structure Scan (Q Γ : Type) where
  state : Q
  head : Nat
  symbol : Γ

inductive Query (Q Γ : Type)
  | state (q : Q)
  | head (i : Nat)
  | cell (i : Nat) (a : Γ)

variable {Q Γ : Type} {n : Nat}

def view (c : Config Q Γ) : Scan Q Γ :=
  ⟨c.state, c.head, c.cells c.head⟩

namespace Machine

variable (M : Machine Q Γ)

def load (x : Word n) : Config Q Γ :=
  ⟨M.start, 0, fun j => if h : j < n then M.code (x ⟨j,h⟩) else M.blank⟩

def applyRule (c : Config Q Γ) (r : Scan Q Γ) : Config Q Γ :=
  let a := M.rule r.state r.symbol
  ⟨a.next, advance r.head a.move, fun i => if i = r.head then a.write else c.cells i⟩

def step (c : Config Q Γ) := M.applyRule c (view c)

def after (x : Word n) : Nat → Config Q Γ
  | 0 => M.load x
  | t+1 => M.step (after x t)

def result (x : Word n) (t : Nat) := M.accept (M.after x t).state

theorem drift (x : Word n) (t : Nat) : (M.after x t).head ≤ t := by
  induction t with
  | zero => exact Nat.le_refl 0
  | succ t ih =>
    let c := M.after x t
    exact Nat.le_trans (advance_le c.head (M.rule c.state (c.cells c.head)).move)
      (Nat.succ_le_succ ih)

/-- One Boolean query of a configuration, including an individual cell. -/
def flag (c : Config Q Γ) : Query Q Γ → Bool
  | .state q => @decide (c.state = q) (M.stateEq _ _)
  | .head i => decide (c.head = i)
  | .cell i a => @decide (c.cells i = a) (M.symbolEq _ _)

def active (c : Config Q Γ) (r : Scan Q Γ) :=
  (M.flag c (.state r.state) && M.flag c (.head r.head)) &&
    M.flag c (.cell r.head r.symbol)

theorem scan_correct (c : Config Q Γ) (r : Scan Q Γ) :
    M.active c r = true ↔ view c = r :=
  ⟨fun yes =>
    have pair := (and_bit _ _).mpr yes
    have first := (and_bit _ _).mpr pair.1
    have state := (@truth _ (M.stateEq c.state r.state)).mp first.1
    have head := (truth (c.head = r.head)).mp first.2
    have cell := (@truth _ (M.symbolEq (c.cells r.head) r.symbol)).mp pair.2
    congr (congr (congrArg Scan.mk state) head) ((congrArg c.cells head).trans cell),
   fun eq => eq ▸ (show M.active c (view c) = true from
     (and_bit _ _).mp ⟨(and_bit _ _).mp
       ⟨(@truth _ (M.stateEq _ _)).mpr rfl, (truth _).mpr rfl⟩,
       (@truth _ (M.symbolEq _ _)).mpr rfl⟩)⟩

end Machine

variable {U V R : Type}

theorem append_size (xs ys : List U) : (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons _ _ ih => exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm

def cross (g : U → V → R) (ys : List V) : List U → List R
  | [] => []
  | x :: xs => ys.map (g x) ++ cross g ys xs

theorem cross_size (g : U → V → R) (ys : List V) (xs : List U) :
    (cross g ys xs).length = xs.length * ys.length := by
  induction xs with
  | nil => exact (Nat.zero_mul _).symm
  | cons i xs ih =>
    exact (append_size (ys.map (g i)) _).trans
      ((add_eq (mapped_length (g i) ys) ih).trans
        ((Nat.add_comm _ _).trans (Nat.succ_mul _ _).symm))

theorem cross_has (g : U → V → R) {ys : List V} {xs : List U}
    {u : U} {v : V} (hx : u ∈ xs) (hy : v ∈ ys) : g u v ∈ cross g ys xs := by
  induction hx with
  | head => exact List.mem_append_left _ (mapped_mem _ hy)
  | tail _ _ ih => exact List.mem_append_right _ ih

def window : Nat → List Nat
  | 0 => [0]
  | t+1 => (t+1) :: window t

theorem window_length (t : Nat) : (window t).length = t+1 := by
  induction t with
  | zero => rfl
  | succ _ ih => exact congrArg Nat.succ ih

theorem window_mem {j t : Nat} (h : j ≤ t) : j ∈ window t := by
  induction t with
  | zero => exact (Nat.le_antisymm h (Nat.zero_le _)).symm ▸
      (show 0 ∈ window 0 from .head _)
  | succ t ih =>
    exact (Nat.lt_or_eq_of_le h).elim (fun lt => .tail _ (ih (Nat.le_of_lt_succ lt)))
      (fun eq => eq.symm ▸ (show t+1 ∈ window (t+1) from .head _))

namespace Machine

variable (M : Machine Q Γ)

def queries (t : Nat) : List (Query Q Γ) :=
  M.states.map Query.state ++
    ((window t).map Query.head ++ cross Query.cell M.symbols (window t))

def scans (t : Nat) : List (Scan Q Γ) :=
  cross (fun q z => ⟨q, z.1, z.2⟩) (cross Prod.mk M.symbols (window t)) M.states

theorem queries_length (t : Nat) :
    (M.queries t).length = M.states.length + ((t+1) + (t+1)*M.symbols.length) :=
  (append_size _ _).trans <| add_eq (mapped_length _ _) <|
    (append_size _ _).trans <| add_eq ((mapped_length _ _).trans (window_length _))
      ((cross_size _ _ _).trans
        (congrArg (fun j => j * M.symbols.length) (window_length t)))

theorem scans_length (t : Nat) :
    (M.scans t).length = M.states.length * ((t+1)*M.symbols.length) :=
  (cross_size _ _ _).trans <| congrArg (Nat.mul M.states.length)
    ((cross_size _ _ _).trans (congrArg (fun j => j * M.symbols.length) (window_length t)))

theorem q_state (t : Nat) (q : Q) : Query.state q ∈ M.queries t :=
  List.mem_append_left _ (mapped_mem _ (M.allStates q))

theorem q_head {j t : Nat} (h : j ≤ t) : Query.head j ∈ M.queries t :=
  List.mem_append_right _ (List.mem_append_left _ (mapped_mem _ (window_mem h)))

theorem q_cell {j t : Nat} (h : j ≤ t) (a : Γ) : Query.cell j a ∈ M.queries t :=
  List.mem_append_right _ (List.mem_append_right _ (cross_has _ (window_mem h) (M.allSymbols a)))

theorem scan_has {t : Nat} (c : Config Q Γ) (h : c.head ≤ t) : view c ∈ M.scans t :=
  cross_has (fun q (z : Nat × Γ) => Scan.mk q z.1 z.2) (M.allStates c.state)
    (cross_has Prod.mk (window_mem h) (M.allSymbols (c.cells c.head)))

end Machine
end PNP.Pure.Tape

#print axioms PNP.Pure.Tape.Machine.drift
#print axioms PNP.Pure.Tape.Machine.scan_correct
#print axioms PNP.Pure.Tape.Machine.scan_has
