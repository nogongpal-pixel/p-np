import PNP.PureSharpArity
import PNP.PureSharpOptimal
import PNP.PureTraceOriginSize

/-!
# Isolating one bit of a legal query

Only the tag, time, and cell-or-state fields are needed here.
The remaining three fields always vanish.
-/

namespace PNP.Pure.Tape.TraceBound.Sharp

variable {n q t i u v : Nat} {k : Fin (n+1)}

abbrev request (n q t i : Nat) := address n q t i 0 0 0
def tagAxis : Fin 6 := ⟨0,by decide⟩

theorem pair_eq {d e : Fin 6} {j : Fin (n+1)}
    (one : d.val = e.val) (two : j.val = k.val) :
    (d,j) = (e,k) := congr (congrArg Prod.mk (Fin.ext one)) (Fin.ext two)

theorem off_time {a : Nat} (off : a ≠ 1) :
    field q t 0 0 0 a = field q u 0 0 0 a := by
  cases a with
  | zero => rfl
  | succ a =>
    cases a with
    | zero => exact (off rfl).elim
    | succ a => cases a with | zero => rfl | succ a => cases a with | zero => rfl | succ a => cases a <;> rfl

theorem time_only (q i : Nat)
    (same : ∀ h, h ≠ k.val → dig t h = dig u h) :
    Only (timeAxis,k) (request n q t i) (request n q u i) := by
  rintro ⟨d,j⟩ diff
  unfold request address
  if col : d.val = 2 then
    rw [ite_eq_left col,ite_eq_left col]
  else
    rw [ite_eq_right col,ite_eq_right col]
    if when_ : d.val = 1 then
      have kdiff : j.val ≠ k.val := fun eq => diff (pair_eq when_ eq)
      change dig (field q t 0 0 0 d.val) j.val = dig (field q u 0 0 0 d.val) j.val
      rw [when_]
      exact same j.val kdiff
    else
      exact congrArg (fun b => dig b j.val) (off_time when_)

theorem column_only (q t : Nat)
    (same : ∀ h, h ≠ k.val → dig i h = dig v h) :
    Only (indexAxis,k) (request n q t i) (request n q t v) := by
  rintro ⟨d,j⟩ diff
  unfold request address
  if col : d.val = 2 then
    rw [ite_eq_left col,ite_eq_left col]
    exact same j.val (fun eq => diff (pair_eq col eq))
  else
    rw [ite_eq_right col,ite_eq_right col]

theorem off_tag {a : Nat} (off : a ≠ 0) :
    field q t 0 0 0 a = field u t 0 0 0 a := by
  cases a with
  | zero => exact (off rfl).elim
  | succ a =>
    cases a with
    | zero => rfl
    | succ a => cases a with | zero => rfl | succ a => cases a with | zero => rfl | succ a => cases a <;> rfl

theorem tag_only (k : Fin (n+1)) :
    Only (tagAxis,k) (request n 0 0 0) (request n (2^k.val) 0 0) := by
  rintro ⟨d,j⟩ diff
  unfold request address
  if col : d.val = 2 then
    rw [ite_eq_left col,ite_eq_left col]
  else
    rw [ite_eq_right col,ite_eq_right col]
    if label : d.val = 0 then
      have kdiff : k.val ≠ j.val := fun eq => diff (pair_eq label eq.symm)
      change dig (field 0 0 0 0 0 d.val) j.val = dig (field (2^k.val) 0 0 0 0 d.val) j.val
      rw [label]
      exact (dig_zero _).trans (Origin.off_power _ _ kdiff).symm
    else
      exact congrArg (fun b => dig b j.val) (off_tag label)

theorem mandatory {p : Program (Pin n)} {l : List (Pin n)} {a : Pin n}
    {x y : Input (Pin n)} (keep : Hostile.Determines p l) (different : Only a x y)
    (bits : output p x ≠ output p y) : a ∈ l := by
  cases Arity.either_mem a l with
  | inl here => exact here
  | inr miss =>
    exact (bits (keep x y (fun j mem => different j (fun e => miss (e ▸ mem))))).elim

theorem all_axis (d : Fin 6) :
    Injective (fun j : Fin (n+1) => (d,j)) :=
  fun _ _ e => congrArg Prod.snd e

end PNP.Pure.Tape.TraceBound.Sharp

#print axioms PNP.Pure.Tape.TraceBound.Sharp.pair_eq
#print axioms PNP.Pure.Tape.TraceBound.Sharp.off_time
#print axioms PNP.Pure.Tape.TraceBound.Sharp.time_only
#print axioms PNP.Pure.Tape.TraceBound.Sharp.column_only
#print axioms PNP.Pure.Tape.TraceBound.Sharp.off_tag
#print axioms PNP.Pure.Tape.TraceBound.Sharp.tag_only
#print axioms PNP.Pure.Tape.TraceBound.Sharp.mandatory
#print axioms PNP.Pure.Tape.TraceBound.Sharp.all_axis
