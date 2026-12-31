import PNP.PureUniversal

/-!
# One fixed verifier for all sufficiently wide witnesses

The first gap in the triple encoding identifies the original input
length L. The virtual word has length K, fixed to L + certSize L.
Its first L bits come from the ordinary triples. Its remaining bits
start after the physical triple encoding. The verifier applies the
original universal check to the entire virtual word, including reads
that cross from the input into the certificate.
-/

namespace PNP.Pure.Tape.Wide

open PNP.Pure.Tape.Lift PNP.Pure.Tape.Universal

variable {M L K i j : Nat} {z : Word M}

def padding (L : Nat) := certSize L + 1

def start (L : Nat) := width L (padding L)

def Gap (z : Word M) (L : Nat) : Prop :=
  stream z (3*L+2) = true ∧ ∀ i, i < L → stream z (3*i+2) = false

def view (z : Word M) (L K : Nat) : Word K :=
  fun i => if i.val < L then stream z (3*i.val+1) else stream z (start L + (i.val-L))

def verifier : Family := fun M z =>
  ∃ L, L ≤ M ∧ ∃ K, K ≤ M ∧ Gap z L ∧ L+certSize L = K ∧ check K (view z L K)

def target (q : Nat → Nat) : Family := fun n x =>
  ∃ y : Word (q n), verifier (n+q n) (append x y)

theorem padding_poly : Poly padding := certSize_poly.add (.constant 1)

theorem room (L : Nat) : L+certSize L ≤ start L :=
  Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
    (Nat.mul_le_mul_right _ (by decide : 1 ≤ 3)))

theorem gap_unique (a : Gap z i) (b : Gap z j) : i = j :=
  Nat.le_antisymm
    (Nat.le_of_not_lt fun lt => Bool.false_ne_true ((a.2 _ lt).symm.trans b.1))
    (Nat.le_of_not_lt fun lt => Bool.false_ne_true ((b.2 _ lt).symm.trans a.1))

theorem offset (j : Nat) : ∀ L, L+j-L = j
  | 0 => Nat.zero_add j
  | L+1 => by
    rw [Nat.succ_add,Nat.succ_sub_succ]
    exact offset j L

theorem view_left (inside : i < K) (lt : i < L) :
    stream (view z L K) i = stream z (3*i+1) :=
  (in_word _ inside).trans (ite_eq_left lt)

theorem view_right (inside : L+j < K) :
    stream (view z L K) (L+j) = stream z (start L+j) :=
  (in_word _ inside).trans
    ((show view z L K ⟨L+j,inside⟩ = stream z (start L + (L+j-L)) from
      ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right _ _))).trans
      (congrArg (fun k => stream z (start L+k)) (offset j L)))

theorem read_iff :
    stream (view z L K) i = true ↔
      ∃ u, u ≤ K ∧ i = u ∧ u < K ∧
        ((u < L ∧ stream z (3*u+1) = true) ∨
          ∃ j, j ≤ K ∧ L+j = u ∧ stream z (start L+j) = true) := by
  constructor
  · intro hit
    have inside : i < K := Nat.lt_of_not_ge fun ge =>
      have no : stream (view z L K) i = false := dite_eq_right (Nat.not_lt_of_ge ge)
      Bool.false_ne_true (no.symm.trans hit)
    refine ⟨i,Nat.le_of_lt inside,rfl,inside,?_⟩
    rcases Nat.lt_or_ge i L with lt | ge
    · exact .inl ⟨lt,(view_left inside lt).symm.trans hit⟩
    · obtain ⟨j,rfl⟩ := difference ge
      exact .inr ⟨j,Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_lt inside),rfl,
        (view_right inside).symm.trans hit⟩
  · rintro ⟨u,_,rfl,inside,hit⟩
    rcases hit with left | ⟨j,_,eq,right⟩
    · exact (view_left inside left.1).trans left.2
    · subst i
      exact (view_right inside).trans right

end PNP.Pure.Tape.Wide

#print axioms PNP.Pure.Tape.Wide.padding_poly
#print axioms PNP.Pure.Tape.Wide.room
#print axioms PNP.Pure.Tape.Wide.gap_unique
#print axioms PNP.Pure.Tape.Wide.offset
#print axioms PNP.Pure.Tape.Wide.view_left
#print axioms PNP.Pure.Tape.Wide.view_right
#print axioms PNP.Pure.Tape.Wide.read_iff
