import PNP.PureTraceTrialData
import PNP.PureBinaryDigits

/-!
# The six decoded axes determine the entire circuit input

Equality of binary readouts is sufficient for comparing two inputs.
Conversely every request of a bounded tuple fits the available fields,
including the endpoint time and the second copy of the source.
-/

namespace PNP.Pure.Tape.TraceBound.Trial

open PNP.Pure.Tape.Universal

variable {M n R t h i j v q a u b w base span r : Nat} {z : Word M}

def Request.input (d : Request) (n : Nat) :=
  address n d.tag d.time d.index d.symbol 0 0

def Request.coord (d : Request) (k : Nat) :=
  if k = 2 then d.index else field d.tag d.time d.symbol 0 0 k

def Request.Bounded (d : Request) (L : Nat) :=
  d.tag ≤ L ∧ d.time ≤ L ∧ d.index ≤ L ∧ d.symbol ≤ L

theorem coord_of_fits {d : Request} {p : Nat → Nat} (agree : Fits d 0 p)
    (k : Nat) (hk : k < 6) : p k = d.coord k := by
  match k with
  | 0 => exact agree.1
  | 1 => exact agree.2.1
  | 2 => exact agree.2.2.1
  | 3 => exact agree.2.2.2.1
  | 4 => exact agree.2.2.2.2.1
  | 5 => exact agree.2.2.2.2.2
  | k+6 => exact (Nat.not_le_of_lt hk (Nat.le_add_left _ _)).elim

theorem same_of_fits {d : Request} (agree : Fits d 0 (point z n base span r)) :
    Same (pins z n (row base span r)) (d.input n) := by
  intro p
  have fieldEq := coord_of_fits agree _ p.1.isLt
  have read := Binary.dig_at z (shift n base span r p.1.val) (Nat.le_of_lt_succ p.2.isLt)
  change dig (point z n base span r p.1.val) p.2.val =
    Lift.stream z ((row base span r + p.1.val*(n+1))+p.2.val) at read
  rw [fieldEq,Nat.add_assoc] at read
  exact read.symm

theorem fits_of_same {d : Request} (space : d.Bounded (2^n))
    (agree : Same (pins z n (row base span r)) (d.input n)) :
    Fits d 0 (point z n base span r) := by
  have read : ∀ k, k < 6 → d.coord k ≤ 2^n → point z n base span r k = d.coord k := by
    intro k hk low
    apply Binary.val_at low
    intro j hj
    unfold shift
    rw [Nat.add_assoc]
    exact agree (⟨k,hk⟩,⟨j,Nat.lt_succ_of_le hj⟩)
  exact ⟨read 0 (by decide) space.1,read 1 (by decide) space.2.1,
    read 2 (by decide) space.2.2.1,read 3 (by decide) space.2.2.2,
    read 4 (by decide) (Nat.zero_le _),read 5 (by decide) (Nat.zero_le _)⟩

theorem ask_bounded (ok : Bounds n R v q a u b w) (ready : Ready n t h i j)
    (r : Nat) : (ask (labels id n v q a u b) n t h i j r).Bounded (2^n) := by
  have len := Nat.le_trans (Nat.le_add_right n n) (twice n)
  have z0 : 0 ≤ 2^n := Nat.zero_le _
  have three := Nat.le_trans ok.three len
  have two : 2 ≤ 2^n := Nat.le_of_succ_le three
  have one : 1 ≤ 2^n := Nat.le_of_succ_le two
  have ofR : ∀ k, k ≤ R → k ≤ 2^n :=
    fun k hk => Nat.le_trans hk (Nat.le_trans (Nat.le_of_succ_le ok.cover) len)
  have source := Nat.le_trans (Nat.le_of_lt ok.2.2.1) len
  have guess := Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt ok.2.2.1) n) (twice n)
  have state := ofR q ok.2.2.2.1
  have read := ofR a ok.2.2.2.2.1
  have next := ofR u ok.2.2.2.2.2.1
  have write := ofR b ok.2.2.2.2.2.2.1
  have tick := Nat.le_of_lt ready.1
  match r with
  | 0 => exact ⟨z0,source,z0,z0⟩
  | 1 => exact ⟨two,z0,z0,z0⟩
  | 2 => exact ⟨one,z0,state,z0⟩
  | 3 => exact ⟨three,z0,source,read⟩
  | 4 => exact ⟨three,z0,guess,read⟩
  | 5 => exact ⟨three,z0,ready.2.2.1,read⟩
  | 6 => exact ⟨two,tick,ready.2.1,z0⟩
  | 7 => exact ⟨one,tick,state,z0⟩
  | 8 => exact ⟨three,tick,ready.2.1,read⟩
  | 9 => exact ⟨one,ready.1,next,z0⟩
  | 10 => exact ⟨three,ready.1,ready.2.1,write⟩
  | 11 => exact ⟨two,ready.1,ready.2.2.2,z0⟩
  | 12 => exact ⟨three,tick,ready.2.2.1,read⟩
  | 13 => exact ⟨three,ready.1,ready.2.2.1,read⟩
  | k+14 => exact ⟨one,Nat.le_refl _,state,z0⟩

theorem reads_of_same (ok : Bounds n R v q a u b w) (ready : Ready n t h i j)
    (agree : ∀ r, r < 15 → Same (pins z n (row base span r))
      ((ask (labels id n v q a u b) n t h i j r).input n)) :
    Reads (point z n base span) (labels id n v q a u b) n t h i j :=
  fun r hr => fits_of_same (ask_bounded ok ready r) (agree r hr)

theorem fields_of_reads {p : Nat → Nat → Nat} {l : Labels}
    (inputs : Reads p l n t h i j) :
    p 6 1 = t ∧ p 6 2 = h ∧ p 5 2 = i ∧ p 11 2 = j :=
  ⟨(inputs 6 (by decide)).2.1,(inputs 6 (by decide)).2.2.1,
    (inputs 5 (by decide)).2.2.1,(inputs 11 (by decide)).2.2.1⟩

end PNP.Pure.Tape.TraceBound.Trial

#print axioms PNP.Pure.Tape.TraceBound.Trial.coord_of_fits
#print axioms PNP.Pure.Tape.TraceBound.Trial.same_of_fits
#print axioms PNP.Pure.Tape.TraceBound.Trial.fits_of_same
#print axioms PNP.Pure.Tape.TraceBound.Trial.ask_bounded
#print axioms PNP.Pure.Tape.TraceBound.Trial.reads_of_same
#print axioms PNP.Pure.Tape.TraceBound.Trial.fields_of_reads
