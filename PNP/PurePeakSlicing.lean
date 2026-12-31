import PNP.PurePeakSingle

/-!
# A test on any sufficiently long extension

The first gap fixes the small arity. The digit sheet then fixes
the exact length seen by the simulated decider. Extra positions at
the end of the combined word are irrelevant to the test.
-/

namespace PNP.Pure.Tape.Peak.Slices

open TraceBound Universal Lift

variable {N n m s t i j k a b p L R I : Nat}
variable {Q Γ : Type} {M : Machine Q Γ} {T : Nat → Nat}
    {x : Word n} {u : Word N} {y : Word s} {z : Word k}

theorem normal (h : valid M T k z) (r : Reads x z) (len : width n (2^n) = p) :
    LengthCode.Test z p (LengthCode.bound M T p) (LengthCode.radix M)
      (LengthCode.number M (LengthCode.radix M)) := by
  obtain ⟨m,_,t,_,b,_,L,_,R,_,I,_,size,time,hr,hi,gap,single,ok⟩ := h
  have same := gap_equal gap r.1
  subst m
  subst L
  subst I
  subst R
  have step := (LengthCode.sized M T b).1.1
  have enough := Nat.le_trans (Nat.le_add_right _ _) step
  have full := Nat.le_trans (Nat.le_of_eq size) enough
  have ht := (single_iff ok.1 (Nat.le_trans (width_ge _ _) full)
    (Nat.le_trans (width_second _ _) full)).mp single
  subst t
  have eq := size.symm.trans len
  exact eq ▸ ok

theorem request_same (r : Reads x u) (len : width n (2^n) = N) :
    request N u ↔ maximal n x := by
  constructor
  · intro yes
    obtain ⟨_,_,h⟩ := (request_iff len r).mp yes
    obtain ⟨top,bit⟩ := h.top r len
    exact (top.bit _).mpr bit
  · intro yes
    obtain ⟨_,_,top,bit⟩ := necessary yes
    exact (request_iff len r).mpr ⟨_,_,top.stands bit r len⟩

theorem read_more (r : Reads x u) (room : 3*n+2 < N) (w : Word m) :
    Reads x (append u w) :=
  r.further room (fun _ lt => stream_left u w lt)

theorem sound (dec : M.Decides T request) (r : Reads x u) (room : 3*n+2 < N)
    (len : width n (2^n) = N+m) (space : m ≤ s)
    (yes : valid M T (N+s) (append u y)) : maximal n x := by
  obtain ⟨good,run⟩ := normal yes (read_more r room y) len
  obtain ⟨w,b⟩ := LengthCode.cut y space
  have fit := LengthCode.sized M T (N+m)
  have table := LengthCode.read_header (d := Index.describe M) fit.2.1 fit.2.2 good
  have bit := DiagonalTime.sound M fit.1 table (LengthCode.source u b _ _ _) run
  exact (request_same (read_more r room w) len).mp ((LengthCode.observed M dec _).mpr bit)


theorem exact_width (dec : M.Decides T request) (r : Reads x u) (room : 3*n+2 < N)
    (len : width n (2^n) = N+m)
    (space : m + LengthCode.reserved (LengthCode.bound M T (N+m)) ≤ s)
    (deep : LengthCode.bound M T (N+m) ≤ s) :
    maximal n x ↔ ∃ y : Word s, valid M T (N+s) (append u y) := by
  refine ⟨?_,fun h => h.elim fun _ yes =>
    sound dec r room len (Nat.le_trans (Nat.le_add_right _ _) space) yes⟩
  intro label
  let w : Word m := fun _ => false
  let L := LengthCode.bound M T (N+m)
  let R := LengthCode.radix M
  let I := LengthCode.number M R
  have want := (request_same (read_more r room w) len).mpr label
  have bit := (LengthCode.observed M dec _).mp want
  have fit := LengthCode.sized M T (N+m)
  obtain ⟨y,b,tab,sh⟩ := LengthCode.fill w L (DiagonalTime.plain M (append u w)) space
  have good := LengthCode.copy_sheet u sh
  have table := LengthCode.read_header (d := Index.describe M) fit.2.1 fit.2.2 good
  have run := DiagonalTime.complete M fit.1 table (LengthCode.source u b _ _ _)
    (LengthCode.copy_table u tab _ _) bit
  have l : L ≤ N+s := Nat.le_trans deep (Nat.le_add_left _ _)
  have p := Nat.le_trans (Nat.le_add_right _ _) fit.1.1
  have full := Nat.le_trans (Nat.le_of_eq len) p
  have hn := Nat.le_trans (width_ge _ _) full
  have ht := Nat.le_trans (width_second _ _) full
  exact ⟨y,n,Nat.le_trans hn l,2^n,Nat.le_trans ht l,N+m,Nat.le_trans p l,L,l,
    R,Nat.le_trans fit.1.2.2.1 l,I,Nat.le_trans fit.2.1 l,len,rfl,rfl,rfl,
    (read_more r room y).1,(single_iff good hn ht).mpr rfl,good,run⟩

end PNP.Pure.Tape.Peak.Slices

#print axioms PNP.Pure.Tape.Peak.Slices.normal
#print axioms PNP.Pure.Tape.Peak.Slices.request_same
#print axioms PNP.Pure.Tape.Peak.Slices.read_more
#print axioms PNP.Pure.Tape.Peak.Slices.sound
#print axioms PNP.Pure.Tape.Peak.Slices.exact_width
