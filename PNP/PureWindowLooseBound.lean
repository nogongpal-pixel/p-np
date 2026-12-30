import PNP.PureWindowLooseClock
import PNP.PureWindowLooseCuts

/-!
# Sufficient overlap forces a single finite reader

For the common clock n+1 with empty certificates, let b and b' be two
consecutive tested windows with b ≤ b'. A cap k gives a reader with
at most 2k+3 states. If the two reader bounds sum to at most b+2,
agreement through b forces equality on every word.

A cofinal sequence of such overlaps therefore gives a single reader
for the whole family. In particular this applies to a sublinear cap
when all sufficiently large windows are tested.
-/

namespace PNP.Pure.Tape.Window.Loose

variable {F : Family} {R S : Type} {a b : Nat} {c w : Nat → Nat}

theorem Reader.Fits.restrict {A : Reader R} (h : A.Fits F b) (le : a ≤ b) : A.Fits F a :=
  fun n low => h n (Nat.le_trans low le)

def MatchesReader (A : Reader R) (F : Family) (b k : Nat) :=
  ∃ (S : Type) (B : Reader S), B.states.length ≤ capacity k ∧ B.Fits F b ∧
    ∀ n x, A.value x n = B.value x n

theorem chain (nondecreasing : ∀ i, w i ≤ w (i+1))
    (overlap : ∀ i, capacity (c i) + capacity (c (i+1)) ≤ w i + 2)
    (fit : ∀ i, NFit (linear (c i)) (fun _ => 0) (w i) F)
    (A : Reader R) (small : A.states.length ≤ capacity (c 0)) (ok : A.Fits F (w 0)) :
    ∀ i, MatchesReader A F (w i) (c i) := by
  intro i
  induction i with
  | zero => exact ⟨_,A,small,ok,fun _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨S,B,size,read,agree⟩ := ih
    obtain ⟨T,C,size',read'⟩ := finite_reader (fit (i+1))
    have bound := Nat.le_trans (Nat.add_le_add size size') (overlap i)
    have eq := B.extend C read (read'.restrict (nondecreasing i)) bound
    exact ⟨T,C,size',read',fun n x => (agree n x).trans (eq n x)⟩

theorem scheduled (unbounded : ∀ n, ∃ i, n ≤ w i) (nondecreasing : ∀ i, w i ≤ w (i+1))
    (overlap : ∀ i, capacity (c i) + capacity (c (i+1)) ≤ w i + 2)
    (fit : ∀ i, NFit (linear (c i)) (fun _ => 0) (w i) F) :
    ∃ (R : Type) (A : Reader R), A.states.length ≤ capacity (c 0) ∧ ∀ b, A.Fits F b := by
  obtain ⟨R,A,size,read⟩ := finite_reader (fit 0)
  refine ⟨R,A,size,?_⟩
  intro b
  obtain ⟨i,le⟩ := unbounded b
  obtain ⟨S,B,_,ok,agree⟩ := chain nondecreasing overlap fit A size read i
  exact fun n low x => (ok n (Nat.le_trans low le) x).trans (bit_congr (agree _ _).symm)

theorem fixed_reader (a : Nat)
    (overlap : ∀ b, a ≤ b → capacity (c b) + capacity (c (b+1)) ≤ b + 2)
    (fit : ∀ b, a ≤ b → NFit (linear (c b)) (fun _ => 0) b F) :
    ∃ (R : Type) (A : Reader R), A.states.length ≤ capacity (c a) ∧ ∀ b, A.Fits F b :=
  scheduled (w := fun i => a+i) (c := fun i => c (a+i))
    (fun n => ⟨n,Nat.le_add_left _ _⟩) (fun _ => Nat.le_succ _)
    (fun _ => overlap _ (Nat.le_add_right _ _)) (fun _ => fit _ (Nat.le_add_right _ _))

theorem all_windows (a : Nat)
    (overlap : ∀ b, a ≤ b → capacity (c b) + capacity (c (b+1)) ≤ b + 2)
    (fit : ∀ b, a ≤ b → NFit (linear (c b)) (fun _ => 0) b F) : InP F :=
  (fixed_reader a overlap fit).elim fun _ ex => ex.elim fun A ha => A.in_p ha.2

def Sublinear (c : Nat → Nat) :=
  ∀ k, ∃ a, ∀ b, a ≤ b → k * c b ≤ b

theorem twice_product (j b : Nat) : j*b + j*b = (j+j)*b :=
  (add_eq (Nat.mul_comm j b) (Nat.mul_comm j b)).trans
    ((Nat.mul_add b j j).symm.trans (Nat.mul_comm b _))

theorem scaled_capacity {k : Nat} (large : 12 ≤ b) (small : 8*k ≤ b) :
    8 * capacity k ≤ 4*b := by
  have first := Nat.add_le_add small small
  have last : 8*3 ≤ b+b := show 12+12 ≤ b+b from Nat.add_le_add large large
  have four : b+b + (b+b) = 4*b :=
    (add_eq (Nat.two_mul b).symm (Nat.two_mul b).symm).trans (twice_product 2 b)
  unfold capacity
  rw [Nat.mul_add,Nat.mul_add]
  exact Nat.le_trans (Nat.add_le_add first last) (Nat.le_of_eq four)

theorem overlap_of_eighth {j k : Nat} (large : 12 ≤ b)
    (h : 8*j ≤ b) (h' : 8*k ≤ b+1) :
    capacity j + capacity k ≤ b + 2 := by
  have p := Nat.le_trans (scaled_capacity large h) (Nat.mul_le_mul_left 4 (Nat.le_succ b))
  have q := scaled_capacity (Nat.le_succ_of_le large) h'
  apply Nat.le_of_mul_le_mul_left (c := 8) _ (Nat.zero_lt_succ _)
  rw [Nat.mul_add]
  exact Nat.le_trans (Nat.add_le_add p q) (Nat.le_trans
    (Nat.le_of_eq (twice_product 4 (b+1))) (Nat.mul_le_mul_left 8 (Nat.le_succ _)))

theorem Sublinear.overlaps (small : Sublinear c) :
    ∃ a, ∀ b, a ≤ b → capacity (c b) + capacity (c (b+1)) ≤ b+2 := by
  obtain ⟨m,tail⟩ := small 8
  refine ⟨m+12,?_⟩
  intro b le
  have mb := Nat.le_trans (Nat.le_add_right m 12) le
  exact overlap_of_eighth (Nat.le_trans (Nat.le_add_left 12 m) le)
    (tail b mb) (tail (b+1) (Nat.le_succ_of_le mb))

theorem sublinear_tail (small : Sublinear c) (a : Nat)
    (fit : ∀ b, a ≤ b → NFit (linear (c b)) (fun _ => 0) b F) : InP F := by
  obtain ⟨m,overlap⟩ := small.overlaps
  exact all_windows (c := c) (a+m)
    (fun b le => overlap b (Nat.le_trans (Nat.le_add_left _ _) le))
    (fun b le => fit b (Nat.le_trans (Nat.le_add_right _ _) le))

theorem sublinear_obstruction (small : Sublinear c) (outside : ¬InNP F) (a : Nat) :
    ¬ (∀ b, a ≤ b → NFit (linear (c b)) (fun _ => 0) b F) :=
  fun fit => outside (p_subset_np (sublinear_tail small a fit))

end PNP.Pure.Tape.Window.Loose

#print axioms PNP.Pure.Tape.Window.Loose.Reader.Fits.restrict
#print axioms PNP.Pure.Tape.Window.Loose.chain
#print axioms PNP.Pure.Tape.Window.Loose.scheduled
#print axioms PNP.Pure.Tape.Window.Loose.fixed_reader
#print axioms PNP.Pure.Tape.Window.Loose.all_windows
#print axioms PNP.Pure.Tape.Window.Loose.twice_product
#print axioms PNP.Pure.Tape.Window.Loose.scaled_capacity
#print axioms PNP.Pure.Tape.Window.Loose.overlap_of_eighth
#print axioms PNP.Pure.Tape.Window.Loose.Sublinear.overlaps
#print axioms PNP.Pure.Tape.Window.Loose.sublinear_tail
#print axioms PNP.Pure.Tape.Window.Loose.sublinear_obstruction
