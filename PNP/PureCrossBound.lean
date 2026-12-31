import PNP.PureCross
import PNP.PureCrossCount
import PNP.PureTriangle
import PNP.PureWindowBudget

/-!
# A lower bound on one-tape time from a fixed comparison matrix

Only halting and correct answers at one length are used. The machine
may be chosen separately for each length. For each cut in the central
interval, the two possible splices force injectivity on the diagonal.
-/

namespace PNP.Pure.Tape.Bounds

open PNP.Pure.Tape.Window
open Triangle

variable {Q Γ : Type} {M : Machine Q Γ} {F : Family} {C k n t L j : Nat} {β : Bool}

def CorrectAt (M : Machine Q Γ) (F : Family) (n t : Nat) :=
  ∀ x : Word n, M.halted (M.after x t).state = true ∧
    (F n x ↔ M.result x t = true)

def history (M : Machine Q Γ) (β : Bool) (t : Nat) (x : Word k) (j : Nat) :=
  Cross.trace M (Triangle.U β x x) (a k+j) t

theorem cut_pos (k j : Nat) : 0 < a k+j :=
  Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.zero_lt_succ 26) (Nat.zero_lt_succ k))
    (Nat.le_add_right _ _)

theorem diagonal_bit (matrix : HasMatrix F) (ok : CorrectAt M F (N k) t)
    (β : Bool) (x : Word k) : M.result (U β x x) t = β :=
  bool_agree ((ok _).2.symm.trans ((matrix k β).2.1 x))

theorem splice_answer (matrix : HasMatrix F) (ok : CorrectAt M F (N k) t)
    (hj : j < J k) {x y : Word k} (same : history M β t x j = history M β t y j) :
    F (N k) (U β x y) ↔ β = true :=
  have first := diagonal_bit matrix ok β x
  have agree := first.trans (diagonal_bit matrix ok β y).symm
  have mixed := Cross.splice (cut_pos k j) (Triangle.left β x y j hj)
    (Triangle.right β x y j hj) (ok _).1 (ok _).1 (ok _).1 same agree
  (ok _).2.trans (bit_congr (mixed.trans first))

theorem injects (matrix : HasMatrix F) (ok : CorrectAt M F (N k) t)
    (β : Bool) (j : Nat) (hj : j < J k) (x y : Word k)
    (same : history M β t x j = history M β t y j) : Same x y :=
  (matrix k β).2.2 x y (splice_answer matrix ok hj same)
    (splice_answer matrix ok hj same.symm)

theorem lower (matrix : HasMatrix F) (ok : CorrectAt M F (N k) t)
    (size : M.states.length ≤ C) (two : 2 ≤ C) (room : J k * C^L ≤ 2^k) :
    J k * L ≤ t :=
  (CrossCount.all_long_power M.states size M.allStates (history M true t)
    (injects matrix ok true) two room).elim fun _ tall => Cross.many tall

def Tall (M : Machine Q Γ) (w : Word (N k)) (L : Nat) :=
  ∀ u, M.halted (M.after w u).state = true →
    (∀ j, j < J k → L ≤ (Cross.trace M w (a k+j) u).length) ∧ J k * L ≤ u

theorem tall_of_trace {w : Word (N k)} (stop : M.halted (M.after w t).state = true)
    (h : ∀ j, j < J k → L ≤ (Cross.trace M w (a k+j) t).length) :
    Tall (k := k) M w L := by
  intro u halt
  have eq : ∀ c, Cross.trace M w c u = Cross.trace M w c t := by
    intro c
    rcases Nat.le_total t u with le | le
    · exact Cross.trace_stable c stop le
    · exact (Cross.trace_stable c halt le).symm
  have all : ∀ j, j < J k → L ≤ (Cross.trace M w (a k+j) u).length :=
    fun j hj => Nat.le_trans (h j hj) (Nat.le_of_eq (congrArg List.length (eq _).symm))
  exact ⟨all,Cross.many all⟩

theorem typical (matrix : HasMatrix F) (ok : CorrectAt M F (N k) t)
    (size : M.states.length ≤ C) (β : Bool) (L : Nat) :
    ∃ good : List (Word k), CrossCount.Distinct good ∧
      (∀ x ∈ good, Tall (k := k) M (U β x x) L) ∧
      2^k ≤ good.length + J k * CrossCount.capacity C L :=
  (CrossCount.many_long M.states size M.allStates (history M β t)
    (injects matrix ok β) L).elim fun good h =>
    ⟨good,h.1,fun x mem => tall_of_trace (ok _).1 (h.2.1 x mem).2,h.2.2⟩

theorem common (matrix : HasMatrix F) (ok : CorrectAt M F (N k) t)
    (size : M.states.length ≤ C)
    (room : J k * (C+1)^L + J k * (C+1)^L < 2^k) :
    ∃ x : Word k, ∀ β, Tall (k := k) M (U β x x) L := by
  obtain ⟨x,off,on⟩ := CrossCount.two_long M.states size M.allStates
    (history M false t) (history M true t) (injects matrix ok false) (injects matrix ok true) room
  exact ⟨x,fun
    | false => tall_of_trace (ok _).1 off
    | true => tall_of_trace (ok _).1 on⟩

theorem local_bound {s : Frame} {b : Nat} (matrix : HasMatrix F)
    (fit : DFit s b F) (low : N k ≤ b) (cap : s.cap ≤ C)
    (two : 2 ≤ C) (room : J k * C^L ≤ 2^k) :
    J k * L ≤ s.time (N k) := by
  obtain ⟨Q,Γ,M,size,stop,ok⟩ := fit
  exact lower (M := M) matrix (fun x => ⟨stop _ low x,ok _ low x⟩)
    (Nat.le_trans size.1 cap) two room

end PNP.Pure.Tape.Bounds

#print axioms PNP.Pure.Tape.Bounds.cut_pos
#print axioms PNP.Pure.Tape.Bounds.diagonal_bit
#print axioms PNP.Pure.Tape.Bounds.splice_answer
#print axioms PNP.Pure.Tape.Bounds.injects
#print axioms PNP.Pure.Tape.Bounds.lower
#print axioms PNP.Pure.Tape.Bounds.tall_of_trace
#print axioms PNP.Pure.Tape.Bounds.typical
#print axioms PNP.Pure.Tape.Bounds.common
#print axioms PNP.Pure.Tape.Bounds.local_bound
