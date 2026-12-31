import PNP.PureLengthPair

/-!
# Length fields and space for the two tables

The five fields are the input length n, the length p of the input and
old certificate, the simulation horizon L, the finite header parameter
R and the integer I representing the header bits. The table sizes are
included to reserve sufficient space in the suffix.
-/

namespace PNP.Pure.Tape.LengthCode

open Universal TraceBound.Binary Cursor

def reserved (L : Nat) := certSize L + span L

def payload (p L R I : Nat) := pair p (pair L (pair R (pair I (reserved L))))

def width (n p L R I : Nat) := room n (payload p L R I)

def total (n p L R I : Nat) := pair n (payload p L R I)

variable {n p L R I n' p' L' R' I' N : Nat}

theorem split (h : total n p L R I = total n' p' L' R' I') :
    n = n' ∧ p = p' ∧ L = L' ∧ R = R' ∧ I = I' := by
  obtain ⟨e, x⟩ := unpair h
  obtain ⟨f, y⟩ := unpair x
  obtain ⟨g, z⟩ := unpair y
  obtain ⟨j, t⟩ := unpair z
  exact ⟨e, f, g, j, (unpair t).1⟩

theorem fields (h : total n p L R I = N) : n ≤ N ∧ p ≤ N ∧ L ≤ N ∧ R ≤ N ∧ I ≤ N := by
  have all : pair n (payload p L R I) ≤ N := Nat.le_of_eq h
  have next := Nat.le_trans (right_le _ _) all
  unfold payload at next
  have later := Nat.le_trans (right_le _ _) next
  have more := Nat.le_trans (right_le _ _) later
  have last := Nat.le_trans (right_le _ _) more
  exact ⟨Nat.le_trans (left_le _ _) all, Nat.le_trans (left_le _ _) next,
    Nat.le_trans (left_le _ _) later, Nat.le_trans (left_le _ _) more,
    Nat.le_trans (left_le _ _) last⟩

theorem space (n p L R I : Nat) : p + reserved L ≤ width n p L R I := by
  have inner := right_le I (reserved L)
  have mid := Nat.le_trans inner (right_le R _)
  have large := Nat.le_trans mid (right_le L _)
  exact Nat.le_trans (Nat.add_le_add_left large p)
    (Nat.le_trans (sum_le _ _) (fits n _))

theorem old_space (n m L R I : Nat) : m + reserved L ≤ width n (n+m) L R I :=
  Nat.le_trans (Nat.add_le_add_right (Nat.le_add_left m n) _) (space _ _ _ _ _)

theorem reserved_poly : Poly reserved :=
  have x := Poly.variableN
  certSize_poly.add (((x.add x).add (.constant 1)).mul (x.add (.constant 1)))

theorem width_poly {s t : Nat → Nat} (hs : Poly s) (ht : Poly t) (R I : Nat) :
    Poly (fun n => width n (s n) (t n) R I) :=
  room_poly Poly.variableN (pair_poly hs (pair_poly ht
    (pair_poly (.constant R) (pair_poly (.constant I) (reserved_poly.compose ht)))))

theorem total_expr {A : Type} {C : Ctx A} {f g l r i : A → Nat}
    (x : Expr C f) (y : Expr C g) (b : Expr C l) (h : Expr C r) (j : Expr C i) :
    Expr C (fun v => total (f v) (g v) (l v) (r v) (i v)) :=
  pair_expr x (pair_expr y (pair_expr b (pair_expr h (pair_expr j
    ((size_form b).add (span_expr b))))))

end PNP.Pure.Tape.LengthCode

#print axioms PNP.Pure.Tape.LengthCode.split
#print axioms PNP.Pure.Tape.LengthCode.fields
#print axioms PNP.Pure.Tape.LengthCode.space
#print axioms PNP.Pure.Tape.LengthCode.old_space
#print axioms PNP.Pure.Tape.LengthCode.reserved_poly
#print axioms PNP.Pure.Tape.LengthCode.width_poly
#print axioms PNP.Pure.Tape.LengthCode.total_expr
