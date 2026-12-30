import PNP.PureLiftRear
import PNP.PureLiftIndex

/-!
# Tracking the origin and every third work cell

Each processed tag supplies one bit. Only positions strictly before
the current index carry data on the simulated tape.
-/

namespace PNP.Pure.Tape.Lift

variable {Q Γ : Type} (M : Machine Q Γ) {n i j : Nat}

def stream (x : Word n) (j : Nat) : Bool :=
  if h : j < n then x ⟨j,h⟩ else false

def takeWord (u : Stream) (n : Nat) : Word n := fun j => u j.val

def emitted (N : Nat) (u : Stream) (i : Nat) :=
  select (tag u (3*i)) (u (minus N (3*(i+1))))

def stored (z : Stream) (i j : Nat) := if j < i then M.code (z j) else M.blank

structure Work (z : Stream) (i : Nat) (a : Nat → Cell Γ) : Prop where
  origin : ∀ j, (a j).1 = decide (j = 0)
  bits : ∀ j, (a (3*j)).2.2 = stored M z i j

variable {M} {z : Stream} {a b : Nat → Cell Γ}

theorem Work.advance (w : Work M z i a) (keep : Preserves a b) :
    Work M z (i+1) (writeBit M b (3*i) (z i)) := by
  have value : writeBit M b (3*i) (z i) (3*i) = ((b (3*i)).1, Kind.blank, M.code (z i)) :=
    put_here _ _ _
  constructor
  · intro j
    have eq := (keep j).1.trans (w.origin j)
    by_cases atI : j = 3*i
    · subst j
      have head := congrArg Prod.fst value
      exact head.trans eq
    · exact (congrArg Prod.fst (put_away _ _ atI)).trans eq
  · intro j
    by_cases atI : j = i
    · subst j
      have cell := congrArg (fun v : Cell Γ => v.2.2) value
      have written : stored M z i.succ i = M.code (z i) := ite_eq_left (Nat.lt_succ_self i)
      exact cell.trans written.symm
    · have diff : 3*j ≠ 3*i := fun e => atI
        (Nat.le_antisymm (Nat.le_of_mul_le_mul_left (Nat.le_of_eq e) (Nat.zero_lt_succ _))
          (Nat.le_of_mul_le_mul_left (Nat.le_of_eq e.symm) (Nat.zero_lt_succ _)))
      have same : stored M z i j = stored M z (i+1) j := by
        by_cases lt : j < i
        · exact (ite_eq_left lt).trans (ite_eq_left (Nat.lt_succ_of_lt lt)).symm
        · have ge : ¬j < i+1 :=
            fun le => atI (Nat.le_antisymm (Nat.le_of_lt_succ le) (Nat.le_of_not_lt lt))
          exact (ite_eq_right lt).trans (ite_eq_right ge).symm
      exact (congrArg (fun v : Cell Γ => v.2.2) (put_away _ _ diff)).trans
        ((keep (3*j)).2.trans ((w.bits j).trans same))

variable (M)

def initialCells (x : Word n) := ((machine M).load x).cells

def initialized (x : Word n) := put (initialCells M x) 0 (true, (initialCells M x 0).2)

theorem initial_match (x : Word n) :
    Matches ((machine M).after x 1) .read 0 (initialized M x) :=
  ⟨rfl, rfl, fun _ => rfl⟩

theorem marked_cell (x : Word n) (j : Nat) :
    initialized M x j =
      (decide (j = 0), (if j < n then Kind.raw (stream x j) else .blank), M.blank) := by
  have before : initialCells M x j =
      (false, (if j < n then Kind.raw (stream x j) else .blank), M.blank) := by
    by_cases below : j < n
    · have cell : initialCells M x j = rawCell M (x ⟨j,below⟩) := dite_eq_left below
      have raw : stream x j = x ⟨j,below⟩ := dite_eq_left below
      have assigned : (if j < n then Kind.raw (stream x j) else .blank) =
          .raw (x ⟨j,below⟩) := (ite_eq_left below).trans (congrArg Kind.raw raw)
      exact cell.trans (congrArg (fun k => (false,k,M.blank)) assigned.symm)
    · have cell : initialCells M x j = blankCell M := dite_eq_right below
      exact cell.trans (congrArg (fun k => (false,k,M.blank)) (ite_eq_right below).symm)
  by_cases origin : j = 0
  · subst j
    have eq := congrArg (fun v : Cell Γ => (true,v.2)) before
    exact (put_here _ _ _).trans eq
  · have off := Bool.eq_false_iff.mpr (fun h => origin ((truth (j=0)).mp h))
    exact (put_away _ _ origin).trans <| before.trans
      (congrArg (fun b => (b, (if j < n then Kind.raw (stream x j) else .blank), M.blank))
        off.symm)

theorem input_zone (x : Word n) : Zone (stream x) (initialized M x) 0 n clearFace := by
  constructor
  · exact fun j lt => False.elim (Nat.not_lt_zero j lt)
  · intro j _ lt
    have eq := congrArg (fun v : Cell Γ => v.2.1) (marked_cell M x j)
    exact eq.trans (ite_eq_left lt)
  · intro j ge
    have eq := congrArg (fun v : Cell Γ => v.2.1) (marked_cell M x j)
    exact eq.trans (ite_eq_right (Nat.not_lt_of_le ge))

theorem input_work (x : Word n) (v : Stream) : Work M v 0 (initialized M x) := by
  constructor
  · intro j
    have eq := congrArg Prod.fst (marked_cell M x j)
    exact eq
  · intro j
    have eq := congrArg (fun z : Cell Γ => z.2.2) (marked_cell M x (3*j))
    exact eq.trans (ite_eq_right (Nat.not_lt_zero j)).symm

end PNP.Pure.Tape.Lift

#print axioms PNP.Pure.Tape.Lift.Work.advance
#print axioms PNP.Pure.Tape.Lift.initial_match
#print axioms PNP.Pure.Tape.Lift.input_zone
#print axioms PNP.Pure.Tape.Lift.input_work
