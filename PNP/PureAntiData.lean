import PNP.PureHierarchyPrefix
import PNP.PureTraceFreeze

/-!
# An inductive certificate with reusable tape constraints

Rows are indexed by a mode, a control state, and a clipped head position.
A row specifies a product of allowed symbol sets, one set per visible column.
Column L represents the entire tail starting there. A tail write must retain
the old set as well as the newly written symbol. Every allowed observation
has a successor row for every possible clipped movement. An accepting
stationary transition is forbidden. Time is not an index.
-/

namespace PNP.Pure.Tape.TraceBound.Anti

open Universal

def Live (z : Data) (t q h : Nat) := z.cert 1 t q h 0 0 = true

def Has (z : Data) (t q h i a : Nat) := z.cert 3 t q h i a = true

def Seed (z : Data) (L R n : Nat) :=
  All R fun q => z.flag 0 q →
    Live z 0 q 0 ∧
    All R fun a =>
      (∀ i, i < n → z.letter (z.input i) a → Has z 0 q 0 i a) ∧
      (z.flag 1 a → All L fun i => n ≤ i → Has z 0 q 0 i a)

def Motion (L h w j : Nat) :=
  Moves h w j ∨ (h = L ∧ j = L)

def Safe (z : Data) (q a u b w : Nat) :=
  q = u → a = b → w = 1 → ¬z.flag 4 q

def Carry (z : Data) (L R t q h k u j b : Nat) :=
  Live z k u j ∧ Has z k u j h b ∧
  All L fun i => (i ≠ h ∨ h = L) →
    All R fun a => Has z t q h i a → Has z k u j i a

def Link (z : Data) (L R t q h a u b w : Nat) :=
  Safe z q a u b w ∧
  All L fun j => Motion L h w j →
    ∃ k, k ≤ L ∧ Carry z L R t q h k u j b

def Closed (z : Data) (L R n : Nat) :=
  Seed z L R n ∧
  All L fun t => All R fun q => All L fun h => Live z t q h →
    All R fun a => Has z t q h h a →
      All R fun u => All R fun b => All R fun w =>
        z.program 5 q a u b w = true → Link z L R t q h a u b w

def check : Family := fun N x =>
  ∃ L, L ≤ N ∧ ∃ R, R ≤ N ∧ ∃ n, n ≤ N ∧
    DiagonalTime.Form x L R n ∧ Closed (DiagonalTime.ports x L R n) L R n

def language (p : Nat → Nat) : Family := fun n x =>
  ∃ y : Word (certSize (p n)), check (n+certSize (p n)) (append x y)

def cap (n : Nat) := n+n

def fixed : Family := language cap

theorem check_iff {N L R n : Nat} {x : Word N} (ok : DiagonalTime.Form x L R n) :
    check N x ↔ Closed (DiagonalTime.ports x L R n) L R n := by
  constructor
  · rintro ⟨l,_,r,_,k,_,form,all⟩
    obtain ⟨le,re,ke⟩ := DiagonalTime.form_unique form ok
    rw [le,re,ke] at all
    exact all
  · intro all
    have len := Nat.le_trans (Nat.le_add_left (certSize L) n) (Nat.le_of_eq ok.1)
    have le := Nat.le_trans (DiagonalTime.visible L) len
    exact ⟨L,le,R,Nat.le_trans ok.2.2.1 le,n,Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_of_eq ok.1),ok,all⟩

end PNP.Pure.Tape.TraceBound.Anti

#print axioms PNP.Pure.Tape.TraceBound.Anti.check_iff
