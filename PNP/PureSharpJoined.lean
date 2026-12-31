import PNP.PureSharpHistory

/-!
# A positive record shared by every input of the same length

Take the union of the cell relations for two runs, on all-zero and
all-one tapes. Both have the same head and state at each time. This
preserves the local implications without needing to store any input
bits in the circuit. The witness represented by the joined table is
the all-zero word.
-/

namespace PNP.Pure.Tape.TraceBound.Sharp.Scan

open Universal Universal.TableauProof

variable {n R t i a : Nat} {x : Word n}

def uniformWord (n : Nat) (b : Bool) := append (solid n b) (solid n b)
def uniform (n : Nat) (b : Bool) := record machine (solid n b) (solid n b)

def plainData (x : Word n) (R : Nat) (b : Bool) : Data where
  program := (ports x R (uniform n b)).program
  input := Lift.stream (solid n b)
  cert := uniform n b

def joined (n : Nat) : Table :=
  fun tag t i a b w =>
    if tag = 3 then uniform n false tag t i a b w || uniform n true tag t i a b w
    else uniform n false tag t i a b w

abbrev data (x : Word n) (R : Nat) := ports x R (joined n)

theorem plain_valid (size : TableauProof.Fits machine (2^n) R n)
    (start : Starts (code machine R) x) (pos : 0 < n)
    (late : (n+n)*2+1 ≤ 2^n) (b : Bool) :
    Tableau (plainData x R b) (2^n) R n := by
  have done := (complete (uniformWord n b) (Nat.lt_add_right _ pos)).1
  have stop : machine.halted (machine.after (uniformWord n b) ((n+n)*2+1)).state = true :=
    congrArg machine.halted done
  have accept := congrArg machine.accept ((machine.stable (uniformWord n b) stop late).trans done)
  exact recorded machine (x := solid n b) (y := solid n b) size
    (prefix_program machine start (uniform n b)) (fun _ _ => rfl)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl) accept

theorem same_head (x : Word n) (R : Nat) (pos : 0 < n) (b : Bool) :
    (data x R).head t i ↔ (plainData x R b).head t i := by
  apply bit_congr
  change (i == (machine.after (uniformWord n false) t).head) =
    (i == (machine.after (uniformWord n b) t).head)
  have big := Nat.lt_add_right n pos
  rw [(history _ big t).2.1,(history (uniformWord n b) big t).2.1]

theorem same_state (x : Word n) (R : Nat) (pos : 0 < n) (b : Bool) :
    (data x R).state t i ↔ (plainData x R b).state t i := by
  apply bit_congr
  change (i == Index.stateIndex machine (machine.after (uniformWord n false) t).state) =
    (i == Index.stateIndex machine (machine.after (uniformWord n b) t).state)
  have big := Nat.lt_add_right n pos
  rw [(history _ big t).1,(history (uniformWord n b) big t).1]

theorem include_cell (b : Bool) (h : (plainData x R b).cell t i a) :
    (data x R).cell t i a := by
  apply (or_bit (uniform n false 3 t i a 0 0) (uniform n true 3 t i a 0 0)).mp
  cases b with
  | false => exact .inl h
  | true => exact .inr h

theorem some_cell (h : (data x R).cell t i a) :
    ∃ b, (plainData x R b).cell t i a := by
  cases (or_bit (uniform n false 3 t i a 0 0) (uniform n true 3 t i a 0 0)).mpr h with
  | inl yes => exact ⟨false,yes⟩
  | inr yes => exact ⟨true,yes⟩

theorem joined_initial (all : ∀ b, Tableau (plainData x R b) (2^n) R n) :
    Initial (data x R) (2^n) R n := by
  have initial := (all false).1
  refine ⟨initial.1,initial.2.1,?_⟩
  intro v hv
  have base := initial.2.2 v hv
  refine ⟨?_,fun flag j hj high => include_cell false (base.2 flag j hj high)⟩
  intro j hj small
  refine ⟨?_,fun letter => include_cell false ((base.1 j hj small).2 letter)⟩
  intro letter
  let b := (data x R).input j
  have chosen : (plainData x R b).input j = b := Lift.in_word _ small
  refine include_cell b (((all b).1.2.2 v hv).1 j hj small |>.1 ?_)
  rw [chosen]
  exact letter

theorem joined_evidence (size : TableauProof.Fits machine (2^n) R n)
    (start : Starts (code machine R) x) (pos : 0 < n)
    (late : (n+n)*2+1 ≤ 2^n) : Evidence x R (joined n) := by
  have all := plain_valid size start pos late
  have head := fun t h b => same_head (t := t) (i := h) x R pos b
  have state := fun t q b => same_state (t := t) (i := q) x R pos b
  refine ⟨fun _ _ => rfl,joined_initial all,?_,(all false).2.2⟩
  intro t ht early
  constructor
  · intro h hh here q hq now v hv old u hu a ha w hw rule
    obtain ⟨b,cell⟩ := some_cell old
    have act := ((all b).2.1 t ht early).1 h hh ((head t h b).mp here)
      q hq ((state t q b).mp now) v hv cell u hu a ha w hw rule
    exact ⟨(state _ _ b).mpr act.1,include_cell b act.2.1,
      fun j hj mv => (head _ _ b).mpr (act.2.2 j hj mv)⟩
  · intro h hh here j hj diff a ha old
    obtain ⟨b,cell⟩ := some_cell old
    exact include_cell b (((all b).2.1 t ht early).2 h hh
      ((head t h b).mp here) j hj diff a ha cell)

end PNP.Pure.Tape.TraceBound.Sharp.Scan

#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.plain_valid
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.same_head
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.same_state
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.include_cell
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.some_cell
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.joined_initial
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.joined_evidence
