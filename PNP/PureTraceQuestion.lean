import PNP.PureTraceTest
import PNP.PureBalanceGrowth

/-!
# One language for all unary size budgets

The first padding triple delimits a doubled input length. The number
of padding triples is the budget. Only the first half of the input
before the padding specifies the tableau problem. The same language
is used for every choice of the budget polynomial.
-/

namespace PNP.Pure.Tape.TraceBound

open PNP.Pure.Tape.Lift PNP.Pure.Tape.Universal

variable {h k n m N : Nat} {w : Word N}

def Gap (w : Word N) (k : Nat) :=
  stream w (3*k+2) = true ∧ ∀ i, i < k → stream w (3*i+2) = false

def Echo (w : Word N) (x : Word h) :=
  ∀ i, i < h → stream w (3*i+1) = stream x i

def Question : Family := fun N w =>
  ∃ h s, 0 < s ∧ N = width (h+h) s ∧ Gap w (h+h) ∧
    ∃ x : Word h, Echo w x ∧
      ∃ R, 2 ≤ R ∧ headSize R ≤ h ∧ HeaderOK x R ∧ Short x R s

theorem gap_equal (a : Gap w n) (b : Gap w m) : n = m :=
  Nat.le_antisymm
    (Nat.le_of_not_lt fun lt => Bool.false_ne_true ((a.2 _ lt).symm.trans b.1))
    (Nat.le_of_not_lt fun lt => Bool.false_ne_true ((b.2 _ lt).symm.trans a.1))

theorem fields (x : Word n) (m : Nat) {i : Nat} (hi : i < n+m) :
    stream (encode x m) (3*i+1) = (symbol x i).2.1 ∧
    stream (encode x m) (3*i+2) = (symbol x i).2.2 :=
  have room : 3*i+2 < width n m := full_tag (Nat.le_refl _) hi
  ⟨(in_word (encode x m) (Nat.le_of_succ_le room)).trans (at_digit x i 1 (by decide)),
   (in_word (encode x m) room).trans (at_digit x i 2 (by decide))⟩

theorem ordinary (x : Word n) (m : Nat) {i : Nat} (hi : i < n) :
    stream (encode x m) (3*i+1) = stream x i ∧ stream (encode x m) (3*i+2) = false := by
  have h := fields x m (Nat.lt_add_right _ hi)
  have eq : symbol x i = fixed (x ⟨i,hi⟩) := dite_eq_left hi
  rw [eq] at h
  exact ⟨h.1.trans (in_word _ hi).symm,h.2⟩

theorem encoded_gap (x : Word n) (pos : 0 < m) : Gap (encode x m) n := by
  have h := fields x m (Nat.lt_add_of_pos_right pos)
  have eq : symbol x n = hole := dite_eq_right (Nat.lt_irrefl _)
  rw [eq] at h
  exact ⟨h.2,fun _ hi => (ordinary x m hi).2⟩

theorem encoded_echo (x : Word n) (m : Nat) : Echo (encode (fullInput x) m) x :=
  fun _ hi => (ordinary (fullInput x) m (Nat.lt_add_right _ hi)).1.trans (stream_left _ _ hi)

theorem double_inj (eq : h+h = k+k) : h = k :=
  Nat.le_antisymm
    (Nat.le_of_not_lt fun lt => Nat.ne_of_lt (Nat.add_lt_add lt lt) eq.symm)
    (Nat.le_of_not_lt fun lt => Nat.ne_of_lt (Nat.add_lt_add lt lt) eq)

theorem width_inj (eq : width h n = width h m) : n = m :=
  have strict : ∀ {i j}, i < j → width h i < width h j :=
    fun {_ _} lt => Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left lt h) (by decide)
  Nat.le_antisymm
    (Nat.le_of_not_lt fun lt => Nat.ne_of_lt (strict lt) eq.symm)
    (Nat.le_of_not_lt fun lt => Nat.ne_of_lt (strict lt) eq)

theorem query_spec (x : Word h) (pos : 0 < m) :
    Question (width (h+h) m) (encode (fullInput x) m) ↔ Reports x m := by
  have echo := encoded_echo x m
  have gap := encoded_gap (fullInput x) pos
  constructor
  · intro query
    obtain ⟨k,s,_,size,delimiter,y,letters,short⟩ := query
    have length := double_inj (gap_equal delimiter gap)
    subst k
    have cost := width_inj size
    subst s
    exact ⟨y,fun i => (in_word y i.isLt).symm.trans
      ((letters _ i.isLt).symm.trans ((echo _ i.isLt).trans (in_word x i.isLt))),short⟩
  · intro reports
    obtain ⟨y,same,short⟩ := reports
    exact ⟨h,m,pos,rfl,gap,y,fun i hi => (echo i hi).trans
      ((in_word x hi).trans ((same _).symm.trans (in_word y hi).symm)),short⟩

def Against (s : Nat → Nat) : Prop :=
  ∃ (Q Γ : Type) (M : Machine Q Γ) (H : Nat),
    ∀ n, H ≤ n → ∀ x : Word n, Accepts M x ↔ ¬Reports x (s n)

variable {Q Γ : Type} (M : Machine Q Γ)

def opposite : Machine Q Γ := { M with accept := fun q => !M.accept q }

theorem opposite_after (x : Word n) (k : Nat) :
    (opposite M).after x k = M.after x k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg M.step ih

theorem opposite_answer {F : Family} {t : Nat → Nat} (ok : M.Decides t F)
    (x : Word n) (le : t n ≤ k) : (opposite M).result x k = true ↔ ¬F n x := by
  have stopped := M.stable x (ok n x).1 le
  have states := (congrArg Config.state (opposite_after M x k)).trans stopped
  have answer : (opposite M).result x k = !M.result x (t n) :=
    congrArg (fun q => !M.accept q) states
  exact (bit_congr answer).trans ((Window.invert_iff _).trans
    ⟨fun no yes => no ((ok n x).2.mp yes),fun no yes => no ((ok n x).2.mpr yes)⟩)

theorem against_of_in_p (quick : InP Question) {g : Nat → Nat} (len : Poly g)
    (pos : ∀ n, 0 < g n) : Against (fun n => g (n+n)) := by
  obtain ⟨U,V,A,T,cost,works⟩ := Transfer.preimage_p quick len
  obtain ⟨H,late⟩ := Balance.eventual (cost.compose (Poly.variableN.add .variableN))
  refine ⟨_,_,opposite A,H,?_⟩
  intro n hn x
  exact (opposite_answer A works (fullInput x) (late n hn)).trans
    ⟨fun no yes => no ((query_spec x (pos _)).mpr yes),
     fun no yes => no ((query_spec x (pos _)).mp yes)⟩


end PNP.Pure.Tape.TraceBound

#print axioms PNP.Pure.Tape.TraceBound.gap_equal
#print axioms PNP.Pure.Tape.TraceBound.fields
#print axioms PNP.Pure.Tape.TraceBound.ordinary
#print axioms PNP.Pure.Tape.TraceBound.encoded_gap
#print axioms PNP.Pure.Tape.TraceBound.encoded_echo
#print axioms PNP.Pure.Tape.TraceBound.double_inj
#print axioms PNP.Pure.Tape.TraceBound.width_inj
#print axioms PNP.Pure.Tape.TraceBound.query_spec
#print axioms PNP.Pure.Tape.TraceBound.opposite_after
#print axioms PNP.Pure.Tape.TraceBound.opposite_answer
#print axioms PNP.Pure.Tape.TraceBound.against_of_in_p
