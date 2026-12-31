import PNP.PureUniversalSlice

/-!
# Window boundaries from the total length alone

A payload of length n has one table of size 6*(L+1)^5. For n ≤ L the
interval of possible totals lies strictly before the next table size.
This leaves every payload bit outside a fixed machine prefix free.
-/

namespace PNP.Pure.Tape.DiagonalTime

open Universal Lift

variable {N L R n i j : Nat} {x : Word N}

def stride (L : Nat) := 6*(L+1)*(L+1)*(L+1)*(L+1)

theorem stride_poly : Poly stride :=
  have s := Poly.variableN.add (.constant 1)
  ((((Poly.constant 6).mul s).mul s).mul s).mul s

theorem radix (L : Nat) : certSize L = stride L * (L+1) := rfl

theorem stride_large (L : Nat) : L < stride L := by
  have grow : ∀ a, a ≤ a * (L+1) :=
    fun a => Nat.le_trans (Nat.le_of_eq (Nat.mul_one a).symm)
      (Nat.mul_le_mul_left _ (Nat.zero_lt_succ _))
  unfold stride
  have first : L+1 ≤ 6*(L+1) :=
    Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
      (Nat.mul_le_mul_right _ (by decide : 1 ≤ 6))
  exact Nat.le_trans first (Nat.le_trans (grow _) (Nat.le_trans (grow _) (grow _)))

theorem unprefix {a b c : Nat} (eq : a+b = a+c) : b = c :=
  Nat.le_antisymm
    (Nat.le_of_not_lt fun lt => Nat.ne_of_lt (Nat.add_lt_add_left lt a) eq.symm)
    (Nat.le_of_not_lt fun lt => Nat.ne_of_lt (Nat.add_lt_add_left lt a) eq)

theorem next_table (le : n ≤ L) (lt : L < j) : n + certSize L < certSize j := by
  have step : n < stride L := Nat.lt_of_le_of_lt le (stride_large L)
  have more := Nat.add_lt_add_right step (certSize L)
  have same : stride L + certSize L = stride L * ((L+1)+1) :=
    Nat.add_comm _ _
  have bigger := Nat.mul_le_mul (lengths_increase stride_poly (Nat.le_of_lt lt))
    (Nat.succ_le_succ lt)
  exact Nat.lt_of_lt_of_le more (Nat.le_trans (Nat.le_of_eq same) bigger)

theorem disjoint (a : n ≤ L) (b : i ≤ j) (eq : n + certSize L = i + certSize j) :
    L = j ∧ n = i := by
  have order : ∀ {x y u v}, x ≤ u → x + certSize u = y + certSize v → v ≤ u :=
    fun {_ _ _ _} h e => Nat.le_of_not_lt fun lt =>
      Nat.ne_of_lt (Nat.lt_of_lt_of_le (next_table h lt) (Nat.le_add_left _ _)) e
  have same := Nat.le_antisymm (order b eq.symm) (order a eq)
  subst j
  exact ⟨rfl,unprefix ((Nat.add_comm _ _).trans (eq.trans (Nat.add_comm _ _)))⟩

theorem visible (L : Nat) : L ≤ certSize L :=
  Nat.le_trans (Nat.le_of_lt (stride_large L)) <|
    Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
      (Nat.mul_le_mul_left (stride L) (Nat.zero_lt_succ L))

def ports (x : Word N) (L R n : Nat) : Data where
  program := fun t q a u b w => stream x (spot R t q a u b w)
  input := stream x
  cert := fun t q a u b w => stream x (n + place L t q a u b w)

def Form (x : Word N) (L R n : Nat) :=
  n+certSize L = N ∧ 2 ≤ R ∧ R ≤ L ∧ n+n ≤ L ∧ headSize R ≤ n ∧ HeaderOK x R

theorem form_unique {l r k : Nat} (u : Form x L R n) (v : Form x l r k) :
    L = l ∧ R = r ∧ n = k := by
  have diff := disjoint (Nat.le_trans (Nat.le_add_right _ _) u.2.2.2.1)
    (Nat.le_trans (Nat.le_add_right _ _) v.2.2.2.1) (u.1.trans v.1.symm)
  exact ⟨diff.1,header_unique u.2.2.2.2.2 v.2.2.2.2.2,diff.2⟩

def Begin (z : Data) (L R n : Nat) :=
  z.head 0 0 ∧
  All R (fun q => z.flag 0 q → z.state 0 q) ∧
  All R (fun a =>
    (∀ i, i < n → z.letter (z.input i) a → z.cell 0 i a) ∧
    (z.flag 1 a → All L (fun i => n ≤ i → z.cell 0 i a)))

def Run (z : Data) (L R n : Nat) :=
  Begin z L R n ∧ (All L fun t => t < L → Act z L R t ∧ Keep z L R t) ∧ Final z L R

def check : Family :=
  fun N x => ∃ L, L ≤ N ∧ ∃ R, R ≤ N ∧ ∃ n, n ≤ N ∧
    Form x L R n ∧ Run (ports x L R n) L R n

theorem check_iff (ok : Form x L R n) :
    check N x ↔ Run (ports x L R n) L R n := by
  constructor
  · rintro ⟨l,_,r,_,k,_,form,all⟩
    obtain ⟨le,re,ke⟩ := form_unique form ok
    rw [le,re,ke] at all
    exact all
  · intro all
    have len := Nat.le_trans (Nat.le_add_left (certSize L) n) (Nat.le_of_eq ok.1)
    have le := Nat.le_trans (visible L) len
    exact ⟨L,le,R,Nat.le_trans ok.2.2.1 le,n,Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_of_eq ok.1),ok,all⟩

end PNP.Pure.Tape.DiagonalTime

#print axioms PNP.Pure.Tape.DiagonalTime.stride_poly
#print axioms PNP.Pure.Tape.DiagonalTime.radix
#print axioms PNP.Pure.Tape.DiagonalTime.stride_large
#print axioms PNP.Pure.Tape.DiagonalTime.unprefix
#print axioms PNP.Pure.Tape.DiagonalTime.next_table
#print axioms PNP.Pure.Tape.DiagonalTime.disjoint
#print axioms PNP.Pure.Tape.DiagonalTime.visible
#print axioms PNP.Pure.Tape.DiagonalTime.form_unique
#print axioms PNP.Pure.Tape.DiagonalTime.check_iff
