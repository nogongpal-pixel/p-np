import PNP.PureSharpFacts
import PNP.PureSharpAddress

/-!
# Every time and position bit is essential

The support also has to contain both low bits of the table tag.
The zero tag reads a fixed zero witness, whereas the initial state
and the initial head each require a true answer.
-/

namespace PNP.Pure.Tape.TraceBound.Sharp.Scan

open Universal

variable {n R : Nat} {p : Program (Pin n)} {x : Word n}

def Tests (p : Program (Pin n)) :=
  decode p 0 0 0 0 0 0 = false ∧
  decode p 1 0 0 0 0 0 = true ∧ decode p 2 0 0 0 0 0 = true ∧
  ∀ j : Fin (n+1), decode p 1 (2^j.val) 0 0 0 0 ≠ true ∧
    decode p 2 0 (2^j.val) 0 0 0 ≠ true

theorem tests (size : TableauProof.Fits machine (2^n) R n)
    (start : Starts (code machine R) x) (valid : Evidence x R (decode p))
    (big : 2 ≤ n) : Tests p := by
  have pos : 0 < n := Nat.le_trans (by decide : 1 ≤ 2) big
  have late := Nat.le_trans size.2.1 size.2.2.1
  refine ⟨(valid.1 0 pos).trans (empty_stream n 0),started size start valid,
    (head_origin size start valid late (Nat.zero_le _)).mpr rfl,?_⟩
  intro j
  have low := Nat.le_of_lt_succ j.isLt
  have within := Nat.pow_le_pow_right (Nat.zero_lt_succ 1) low
  exact ⟨restart_power size start valid big low,fun hit =>
    Nat.ne_of_lt (Nat.pow_pos (Nat.zero_lt_succ 1))
      ((head_origin size start valid late within).mp hit).symm⟩

theorem necessary (h : Tests p) {l : List (Pin n)} (keep : Hostile.Determines p l)
    (j : Fin (n+1)) : (timeAxis,j) ∈ l ∧ (indexAxis,j) ∈ l := by
  have flip : ∀ b, b ≠ j.val → dig 0 b = dig (2^j.val) b :=
    fun b ne => (dig_zero _).trans (Origin.off_power _ _ (Ne.symm ne)).symm
  exact ⟨mandatory keep (time_only (k := j) 1 0 flip)
    (fun same => (h.2.2.2 j).1 (same.symm.trans h.2.1)),
    mandatory keep (column_only (k := j) 2 0 flip)
    (fun same => (h.2.2.2 j).2 (same.symm.trans h.2.2.1))⟩

theorem support (h : Tests p) (pos : 0 < n)
    {l : List (Pin n)} (keep : Hostile.Determines p l) :
    n+n+4 ≤ l.length := by
  let low : Fin (n+1) := ⟨0,Nat.zero_lt_succ _⟩
  let high : Fin (n+1) := ⟨1,Nat.succ_lt_succ pos⟩
  have first : (tagAxis,low) ∈ l := mandatory keep (tag_only low)
    (fun eq => Bool.false_ne_true (h.1.symm.trans (eq.trans h.2.1)))
  have second : (tagAxis,high) ∈ l := mandatory keep (tag_only high)
    (fun eq => Bool.false_ne_true (h.1.symm.trans (eq.trans h.2.2.1)))
  obtain ⟨one,len1,next1⟩ := Arity.remove_one first
  have ne : (tagAxis,low) ≠ (tagAxis,high) :=
    fun e => (by decide : 0 ≠ 1) (congrArg (fun a => a.2.val) e)
  obtain ⟨two,len2,next2⟩ := Arity.remove_one (next1 _ second ne)
  have raw : n+1+(n+1) ≤ two.length := two_lists _ _ (all_axis timeAxis) (all_axis indexAxis)
    (fun _ _ e => (by decide : 1 ≠ 2) (congrArg (fun a => a.1.val) e))
    (fun j => next2 _ (next1 _ (necessary h keep j).1
        (fun e => (by decide : 0 ≠ 1) (congrArg (fun a => a.1.val) e)))
      (fun e => (by decide : 0 ≠ 1) (congrArg (fun a => a.1.val) e)))
    (fun j => next2 _ (next1 _ (necessary h keep j).2
        (fun e => (by decide : 0 ≠ 2) (congrArg (fun a => a.1.val) e)))
      (fun e => (by decide : 0 ≠ 2) (congrArg (fun a => a.1.val) e)))
  rw [Nat.succ_add] at raw
  rw [← len1,← len2]
  exact Nat.succ_le_succ (Nat.succ_le_succ raw)

end PNP.Pure.Tape.TraceBound.Sharp.Scan

#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.tests
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.necessary
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.support
