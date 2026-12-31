import PNP.PureSharpFold

/-!
# Only two coordinates can range over the whole time bound

In the positive tableau the symbol label is always bounded by R.
The last two arguments of the circuit are zero. Thus agreement on
the restricted queries is enough to transport a certificate.
-/

namespace PNP.Pure.Tape.TraceBound.Sharp

open Universal

variable {n R : Nat} {x : Word n} {T U : Table}

def Agree (L R : Nat) (T U : Table) :=
  ∀ tag t i a, tag < 4 → t ≤ L → i ≤ L → a ≤ R →
    T tag t i a 0 0 = U tag t i a 0 0

theorem transport (room : n+n ≤ 2^n) (labels : R ≤ 2^n)
    (same : Agree (2^n) R T U) (old : Evidence x R U) : Evidence x R T := by
  let a := ports x R T
  let b := ports x R U
  have low := Nat.zero_le (2^n)
  have zeroR := Nat.zero_le R
  have input := Nat.le_trans (Nat.le_add_right n n) room
  have guess : ∀ i, i < n → a.guess i = b.guess i :=
    fun i hi => same 0 i 0 0 (by decide) (Nat.le_trans (Nat.le_of_lt hi) input) low zeroR
  have state : ∀ t q, t ≤ 2^n → q ≤ R → (a.state t q ↔ b.state t q) :=
    fun t q ht hq => bit_congr (same 1 t q 0 (by decide) ht (Nat.le_trans hq labels) zeroR)
  have head : ∀ t h, t ≤ 2^n → h ≤ 2^n → (a.head t h ↔ b.head t h) :=
    fun t h ht hh => bit_congr (same 2 t h 0 (by decide) ht hh zeroR)
  have cell : ∀ t i v, t ≤ 2^n → i ≤ 2^n → v ≤ R → (a.cell t i v ↔ b.cell t i v) :=
    fun t i v ht hi hv => bit_congr (same 3 t i v (by decide) ht hi hv)
  have init := old.2.1
  refine ⟨fun i hi => (guess _ hi).trans (old.1 i hi),
    ⟨(head 0 0 low low).mpr init.1,
    fun q hq flag => (state 0 q low hq).mpr (init.2.1 q hq flag),?_⟩,?_,
    fun q hq yes => old.2.2.2 q hq ((state _ _ (Nat.le_refl _) hq).mp yes)⟩
  · intro v hv
    have first := init.2.2 v hv
    refine ⟨?_,fun flag i hi over => (cell 0 i v low hi hv).mpr (first.2 flag i hi over)⟩
    intro i hi lt
    have orig := first.1 i hi lt
    refine ⟨fun read => (cell 0 i v low (Nat.le_trans hi input) hv).mpr (orig.1 read),?_⟩
    intro read
    have trueGuess : b.letter (b.guess i) v := by
      rw [← guess i lt]
      exact read
    exact (cell _ _ _ low (Nat.le_trans (Nat.add_le_add_left hi n) room) hv).mpr
      (orig.2 trueGuess)
  · intro t ht early
    have step := old.2.2.1 t ht early
    constructor
    · intro h hh atHead q hq atState v hv atCell u hu d hd w hw allowed
      have act := step.1 h hh ((head _ _ ht hh).mp atHead)
        q hq ((state _ _ ht hq).mp atState) v hv ((cell _ _ _ ht hh hv).mp atCell)
        u hu d hd w hw allowed
      exact ⟨(state _ _ early hu).mpr act.1,(cell _ _ _ early hh hd).mpr act.2.1,
        fun j hj mv => (head _ _ early hj).mpr (act.2.2 j hj mv)⟩
    · intro h hh atHead i hi diff v hv before
      exact (cell _ _ _ early hi hv).mpr
        (step.2 h hh ((head _ _ ht hh).mp atHead) i hi diff v hv
          ((cell _ _ _ ht hi hv).mp before))

def Room (R n r u : Nat) :=
  R ≤ top r ∧ n+n ≤ top r ∧ u < top r

variable {Q Γ : Type} {M : Machine Q Γ} {r k u s : Nat} {p : Program (Pin r)}

theorem extend_two (legal : Legal M R) (room : Room R n r u) (width : r+k = n)
    (stop : M.halted (M.after (fullInput x) u).state = true)
    (small : Compact M x p) :
    ∃ q : Program (Pin n), q.size ≤ p.size + (k+k) ∧
      Agree (2^n) R (decode q) (exactTable M x) := by
  obtain ⟨q,cost,eval⟩ := fold_run n k p
  refine ⟨q,cost,?_⟩
  intro tag t i a ht he hi ha
  obtain ⟨time,col,first,second,eqt,eqi,same⟩ := fold_address width tag a 0 0 he hi
  have read := record_clip legal room.1 stop room.2.2 room.2.1
  have le : a ≤ top (r+1) := Nat.le_trans ha (Nat.le_trans room.1
    (Nat.le_trans (Nat.le_of_lt (top_iff.mp (Nat.le_refl _))) (endpoint_le r)))
  have old := small tag time col a 0 0 (Nat.lt_trans ht (by decide))
    first second le (Nat.zero_le _) (Nat.zero_le _)
  refine (eval _).trans ((program_respects p same).trans (old.trans ?_))
  rw [← read tag time col a 0 0,eqt,eqi]
  exact read _ _ _ _ _ _

theorem two_axis_lower (legal : Legal M R) (len : n+n ≤ 2^n)
    (start : Starts (code M R) x) (hard : Lower M R x s) (room : Room R n r u)
    (width : r+k = n) (stop : M.halted (M.after (fullInput x) u).state = true)
    (small : Compact M x p) : s < p.size + (k+k) := by
  obtain ⟨q,cost,agree⟩ := extend_two legal room width stop small
  have fit := fits_prefix legal len start
  exact Nat.lt_of_lt_of_le (hard.2.2 q (transport len fit.2.2.1 agree hard.2.1)) cost

theorem excess_lower (legal : Legal M R) (len : n+n ≤ 2^n)
    (start : Starts (code M R) x) (hard : Lower M R x s)
    (room : Room R n r u) (narrow : r ≤ n)
    (stop : M.halted (M.after (fullInput x) u).state = true)
    {b : Nat} (budget : n+n+b ≤ s) (small : Compact M x p) :
    r+r+b < p.size := by
  obtain ⟨k,width⟩ := Nat.le.dest narrow
  have size := two_axis_lower legal len start hard room width stop small
  have add : r+r+b+(k+k) = n+n+b := by
    rw [Nat.add_right_comm (r+r) b,Nat.add_add_add_comm r r k k,width]
  exact Nat.lt_of_add_lt_add_right
    (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_of_eq add) budget) size)

end PNP.Pure.Tape.TraceBound.Sharp

#print axioms PNP.Pure.Tape.TraceBound.Sharp.transport
#print axioms PNP.Pure.Tape.TraceBound.Sharp.extend_two
#print axioms PNP.Pure.Tape.TraceBound.Sharp.two_axis_lower
#print axioms PNP.Pure.Tape.TraceBound.Sharp.excess_lower
