import PNP.PureSharpFold
import PNP.PureArityInputs

/-!
# Counting disjoint blocks of input pins

A list containing two disjoint injected finite intervals has length
at least the sum of the interval lengths. The list may have repeated
entries. No finite-choice or extensionality principle is needed.
-/

namespace PNP.Pure.Tape.TraceBound.Sharp

variable {W : Type} {k m n : Nat} {l : List W}

def Injective (f : Fin k → W) := ∀ i j, f i = f j → i = j

theorem strip (f : Fin k → W) (inj : Injective f) (has : ∀ j, f j ∈ l) :
    ∃ rest : List W, k + rest.length = l.length ∧
      ∀ x, x ∈ l → (∀ i, f i ≠ x) → x ∈ rest := by
  induction k generalizing l with
  | zero => exact ⟨l,Nat.zero_add _,fun _ mem _ => mem⟩
  | succ k ih =>
    let first : Fin (k+1) := ⟨0,Nat.zero_lt_succ _⟩
    obtain ⟨t,len,other⟩ := Arity.remove_one (has first)
    let g := fun i : Fin k => f i.succ
    have unique : Injective g := fun i j eq => Fin.succ_inj.mp (inj i.succ j.succ eq)
    have ready : ∀ i, g i ∈ t := fun i =>
      other _ (has i.succ) (fun same => Nat.noConfusion (congrArg Fin.val (inj _ _ same)))
    obtain ⟨rest,sizes,all⟩ := ih g unique ready
    refine ⟨rest,?_,fun x mem diff => all _ (other _ mem (diff first)) (fun j => diff j.succ)⟩
    exact (Nat.succ_add _ _).trans ((congrArg Nat.succ sizes).trans len)

theorem two_lists (f : Fin k → W) (g : Fin m → W)
    (fi : Injective f) (gi : Injective g) (sep : ∀ i j, f i ≠ g j)
    (left : ∀ i, f i ∈ l) (right : ∀ j, g j ∈ l) :
    k+m ≤ l.length := by
  obtain ⟨t,len,ready⟩ := strip f fi left
  obtain ⟨u,tail,_⟩ := strip g gi (fun j => ready _ (right j) (fun i => sep i j))
  rw [← len,← tail]
  exact Nat.add_le_add_left (Nat.le_add_right _ _) _

variable {r s : Nat}

def slice (d : Fin 6) (room : r+k ≤ n+1) (j : Fin k) : Pin n :=
  (d,⟨r+j.val,Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt r) room⟩)

theorem cancel {a b c : Nat} (eq : a+b = a+c) : b = c :=
  Nat.le_antisymm
    (Nat.le_of_not_lt (fun h => Nat.ne_of_lt (Nat.add_lt_add_left h _) eq.symm))
    (Nat.le_of_not_lt (fun h => Nat.ne_of_lt (Nat.add_lt_add_left h _) eq))

theorem slice_inj (d : Fin 6) (room : r+k ≤ n+1) : Injective (slice d room) :=
  fun _ _ eq => Fin.ext (cancel (congrArg (fun p => p.2.val) eq))

theorem interval_bound {pins : List (Pin n)}
    (one : r+k ≤ n+1) (two : s+m ≤ n+1)
    (left : ∀ j, slice timeAxis one j ∈ pins)
    (right : ∀ j, slice indexAxis two j ∈ pins) :
    k+m ≤ pins.length :=
  two_lists _ _ (slice_inj _ _) (slice_inj _ _)
    (fun _ _ eq => (show 1 ≠ 2 by decide) (congrArg (fun p => p.1.val) eq))
    left right

end PNP.Pure.Tape.TraceBound.Sharp

#print axioms PNP.Pure.Tape.TraceBound.Sharp.strip
#print axioms PNP.Pure.Tape.TraceBound.Sharp.two_lists
#print axioms PNP.Pure.Tape.TraceBound.Sharp.cancel
#print axioms PNP.Pure.Tape.TraceBound.Sharp.slice_inj
#print axioms PNP.Pure.Tape.TraceBound.Sharp.interval_bound
