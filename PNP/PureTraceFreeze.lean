import PNP.PureTraceShrink
import PNP.PureTraceCone

/-!
# Absorbing states and saturation of the exact table

When a computation has stopped, its head and cells are fixed as well
as its state. A remote column still contains blank. A single saturation
map therefore handles both late times and unused addresses.
-/

namespace PNP.Pure.Tape.TraceBound

open PNP.Pure.Tape.Universal PNP.Pure.Tape.Universal.TableauProof

variable {Q Γ : Type} {M : Machine Q Γ} {n r t u i R : Nat} {x : Word n}

def Alike (c d : Config Q Γ) :=
  c.state = d.state ∧ c.head = d.head ∧ ∀ j, c.cells j = d.cells j

theorem after_stop (stop : M.halted (M.after x u).state = true) (late : u ≤ t) :
    Alike (M.after x t) (M.after x u) := by
  induction late with
  | refl => exact ⟨rfl,rfl,fun _ => rfl⟩
  | @step k _ ih =>
    let c := M.after x k
    have run := M.absorbing c.state ((congrArg M.halted ih.1).trans stop) (c.cells c.head)
    exact ⟨(congrArg Instruction.next run).trans ih.1,
      (congrArg (fun a : Instruction Q Γ => advance c.head a.move) run).trans ih.2.1,
      fun j =>
        (show (M.step c).cells j = c.cells j from by
          if eq : j = c.head then
            rw [eq]
            exact (changed M c).trans (congrArg Instruction.write run)
          else
            exact untouched M c eq).trans (ih.2.2 j)⟩

theorem clip_time (stop : M.halted (M.after x u).state = true) (low : u < top r)
    (t : Nat) : Alike (M.after x (clip r t)) (M.after x t) := by
  if fits : t ≤ top r then
    rw [clip_low fits]
    exact ⟨rfl,rfl,fun _ => rfl⟩
  else
    rw [clip_high fits]
    have a := after_stop stop (Nat.le_of_lt low)
    have b := after_stop stop (Nat.le_trans (Nat.le_of_lt low)
      (Nat.le_of_lt (Nat.lt_of_not_ge fits)))
    exact ⟨a.1.trans b.1.symm,a.2.1.trans b.2.1.symm,
      fun j => (a.2.2 j).trans (b.2.2 j).symm⟩

theorem never_near (stop : M.halted (M.after x u).state = true) (low : u < top r)
    (t : Nat) : (M.after x t).head < top r := by
  if late : u ≤ t then
    rw [(after_stop stop late).2.1]
    exact Nat.lt_of_le_of_lt (M.drift x u) low
  else
    exact Nat.lt_of_le_of_lt (M.drift x t) (Nat.lt_trans (Nat.lt_of_not_ge late) low)

theorem far_blank (stop : M.halted (M.after x u).state = true) (low : u < top r)
    (len : n ≤ top r) (high : top r ≤ i) (t : Nat) :
    (M.after x t).cells i = M.blank := by
  induction t with
  | zero => exact dite_eq_right (Nat.not_lt_of_ge (Nat.le_trans len high))
  | succ t ih =>
    exact (untouched M _ (Nat.ne_of_lt
      (Nat.lt_of_lt_of_le (never_near stop low t) high)).symm).trans ih

theorem clip_cell (stop : M.halted (M.after x u).state = true) (low : u < top r)
    (len : n ≤ top r) (t i : Nat) :
    (M.after x (clip r t)).cells (clip r i) = (M.after x t).cells i := by
  refine ((clip_time stop low t).2.2 _).trans ?_
  if fits : i ≤ top r then
    rw [clip_low fits]
  else
    rw [clip_high fits]
    exact (far_blank stop low len (Nat.le_refl _) t).trans
      (far_blank stop low len (Nat.le_of_lt (Nat.lt_of_not_ge fits)) t).symm

theorem clip_bit {k : Nat} (low : k < top r) (i : Nat) :
    (clip r i == k) = (i == k) := by
  if fits : i ≤ top r then
    rw [clip_low fits]
  else
    rw [clip_high fits]
    exact bool_agree (TableauProof.number.trans (Iff.trans
      (show top r = k ↔ i = k from
        ⟨fun h => ((Nat.ne_of_lt low).symm h).elim,
         fun h => ((Nat.ne_of_lt (Nat.lt_trans low (Nat.lt_of_not_ge fits))).symm h).elim⟩)
      TableauProof.number.symm))

theorem empty_stream (n t : Nat) : Lift.stream (zeroWord n) t = false :=
  if inside : t < n then Lift.in_word _ inside else outside _ _ inside

theorem record_clip (legal : Legal M R) (bound : R ≤ top r)
    (stop : M.halted (M.after (fullInput x) u).state = true) (low : u < top r)
    (len : n+n ≤ top r) (tag t i a b w : Nat) :
    exactTable M x tag (clip r t) (clip r i) (clip r a) (clip r b) (clip r w) =
      exactTable M x tag t i a b w := by
  have states := Nat.le_trans legal.2.1 bound
  have symbols := Nat.le_trans legal.2.2 bound
  match tag with
  | 0 => exact (empty_stream n _).trans (empty_stream n _).symm
  | 1 =>
    change (clip r i == Index.stateIndex M (M.after (fullInput x) (clip r t)).state) =
      (i == Index.stateIndex M (M.after (fullInput x) t).state)
    rw [(clip_time stop low t).1]
    exact clip_bit (Roster.state_lt M states _) i
  | 2 =>
    change (clip r i == (M.after (fullInput x) (clip r t)).head) =
      (i == (M.after (fullInput x) t).head)
    rw [(clip_time stop low t).2.1]
    exact clip_bit (never_near stop low t) i
  | 3 =>
    change (clip r a == Index.symbolIndex M ((M.after (fullInput x) (clip r t)).cells (clip r i))) =
      (a == Index.symbolIndex M ((M.after (fullInput x) t).cells i))
    rw [clip_cell stop low len t i]
    exact clip_bit (Roster.symbol_lt M symbols _) a
  | _+4 => rfl

end PNP.Pure.Tape.TraceBound

#print axioms PNP.Pure.Tape.TraceBound.after_stop
#print axioms PNP.Pure.Tape.TraceBound.clip_time
#print axioms PNP.Pure.Tape.TraceBound.never_near
#print axioms PNP.Pure.Tape.TraceBound.far_blank
#print axioms PNP.Pure.Tape.TraceBound.clip_cell
#print axioms PNP.Pure.Tape.TraceBound.clip_bit
#print axioms PNP.Pure.Tape.TraceBound.empty_stream
#print axioms PNP.Pure.Tape.TraceBound.record_clip
