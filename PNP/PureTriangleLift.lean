import PNP.PureLiftProgram

/-!
# A fixed increasing NP family after three applications of Lift

The underlying verifier determines the new language. Its encoding of
an original word uses the specified witness width only in the first
stage. The other two stages use the input length as witness width.
-/

namespace PNP.Pure.Tape.Triangle

open PNP.Pure.Tape.Lift

variable {Q Γ : Type} {n : Nat} {G V : Family} {T p : Nat → Nat}

def M₂ (M : Machine Q Γ) := machine (machine M)

def T₂ (T : Nat → Nat) := clock (clock T)

def H (M : Machine Q Γ) (T : Nat → Nat) : Family := raised (M₂ M) (T₂ T)

def twice (n : Nat) := width n n

def encodedLength (n m : Nat) := twice (twice (width n m))

def triple (x : Word n) (m : Nat) : Word (encodedLength n m) :=
  encode (encode (encode x m) (width n m)) (twice (width n m))

theorem product (a b : Nat) : ∀ n, a*(b*n) = (a*b)*n
  | 0 => rfl
  | n+1 => (Nat.mul_add a (b*n) b).trans (congrArg (fun v => v+a*b) (product a b n))

theorem combined (a b m : Nat) : a*m + b*m = (a+b)*m :=
  (add_eq (Nat.mul_comm a m) (Nat.mul_comm b m)).trans
    ((Nat.mul_add m a b).symm.trans (Nat.mul_comm _ _))

theorem twice_eq (n : Nat) : twice n = 6*n :=
  (Nat.mul_add _ _ _).trans (twice_three n)

theorem encoded_length (n m : Nat) : encodedLength n m = 108*(n+m) :=
  (twice_eq _).trans ((congrArg (6*·) (twice_eq _)).trans
    ((product 6 6 _).trans (product 36 3 _)))

theorem encoded_poly (len : Poly p) : Poly (fun n => encodedLength n (p n)) :=
  have stage := (Poly.constant 3).mul (Poly.variableN.add len)
  have middle := (Poly.constant 3).mul (stage.add stage)
  (Poly.constant 3).mul (middle.add middle)

variable (M : Machine Q Γ)

theorem lifted (poly : Poly T) (decides : M.Decides T V) :
    (machine M).Decides (clock T) (verifier M T) :=
  fun n x => (chunks 5 n).elim fun _ h => h.elim fun _ eq =>
    ⟨(semantics M poly decides x eq.2 eq.1).1,Iff.rfl⟩

theorem lifted_twice (poly : Poly T) (decides : M.Decides T V) :
    (M₂ M).Decides (T₂ T) (verifier (machine M) (clock T)) :=
  lifted (machine M) (clock_poly poly) (lifted M poly decides)

theorem H_np (poly : Poly T) (decides : M.Decides T V) : InNP (H M T) :=
  raised_np (M₂ M) (clock_poly (clock_poly poly)) (lifted_twice M poly decides)

theorem H_increasing (poly : Poly T) (decides : M.Decides T V) :
    ∀ n, Increasing (H M T n) :=
  increasing (M₂ M) (clock_poly (clock_poly poly)) (lifted_twice M poly decides)

theorem middle (poly : Poly T) (decides : M.Decides T V) :
    Embeds (raised M T) (raised (machine M) (clock T)) (fun n => n) :=
  fun n x => (projects (machine M) (clock_poly poly) (lifted M poly decides) x n).symm

theorem outer (poly : Poly T) (decides : M.Decides T V) :
    Embeds (raised (machine M) (clock T)) (H M T) (fun n => n) :=
  middle (machine M) (clock_poly poly) (lifted M poly decides)

theorem triple_iff (poly : Poly T) (decides : M.Decides T V)
    (spec : ∀ n (x : Word n), G n x ↔ ∃ y : Word (p n), V (n+p n) (append x y))
    (n : Nat) (x : Word n) :
    G n x ↔ H M T (encodedLength n (p n)) (triple x (p n)) :=
  (spec n x).trans ((projects M poly decides x (p n)).symm.trans
    ((middle M poly decides _ _).trans (outer M poly decides _ _)))

theorem small_preimage (poly : Poly T) (decides : M.Decides T V) (len : Poly p)
    (spec : ∀ n (x : Word n), G n x ↔ ∃ y : Word (p n), V (n+p n) (append x y))
    (small : Small (H M T)) : Small G :=
  small_of_lift (G := raised M T) (fun n x =>
    (spec n x).trans (projects M poly decides x (p n)).symm) len
    (small_of_lift (middle M poly decides) .variableN
      (small_of_lift (outer M poly decides) .variableN small))

theorem expose (poly : Poly T) (decides : M.Decides T V) (x : Word n) :
    H M T (width n 0) (encode x 0) ↔ (M₂ M).result x (T₂ T n) = true :=
  (projects (M₂ M) (clock_poly (clock_poly poly)) (lifted_twice M poly decides) x 0).trans
    ⟨fun h => h.elim fun _ yes => yes,fun yes => ⟨fun _ => false,yes⟩⟩

end PNP.Pure.Tape.Triangle

#print axioms PNP.Pure.Tape.Triangle.product
#print axioms PNP.Pure.Tape.Triangle.combined
#print axioms PNP.Pure.Tape.Triangle.twice_eq
#print axioms PNP.Pure.Tape.Triangle.encoded_length
#print axioms PNP.Pure.Tape.Triangle.encoded_poly
#print axioms PNP.Pure.Tape.Triangle.lifted
#print axioms PNP.Pure.Tape.Triangle.lifted_twice
#print axioms PNP.Pure.Tape.Triangle.H_np
#print axioms PNP.Pure.Tape.Triangle.H_increasing
#print axioms PNP.Pure.Tape.Triangle.middle
#print axioms PNP.Pure.Tape.Triangle.outer
#print axioms PNP.Pure.Tape.Triangle.triple_iff
#print axioms PNP.Pure.Tape.Triangle.small_preimage
#print axioms PNP.Pure.Tape.Triangle.expose
