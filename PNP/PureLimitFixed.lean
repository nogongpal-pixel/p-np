import PNP.PureTriangle
import PNP.PurePadPullback

/-!
# Fixing every certificate bit leaves the comparison matrices intact

Fix a bit b before the input length is chosen. The resulting language
is decidable in polynomial time by pulling back a constant suffix. It
remains increasing and agrees with the original existential projection
at every entry of both comparison matrices.
-/

namespace PNP.Pure.Tape.Limit

open Triangle

variable {Q Γ : Type} {n m i k : Nat} {T p : Nat → Nat} {V : Family}

def constant (b : Bool) (m : Nat) : Word m := fun _ => b

def suffix (V : Family) (p : Nat → Nat) (b : Bool) : Family :=
  fun n x => V (n+p n) (append x (constant b (p n)))

theorem suffix_bit (x : Word n) (b : Bool) (lo : n ≤ i) (lt : i < n+m) :
    append x (constant b m) ⟨i,lt⟩ = b :=
  (difference lo).elim fun j pos =>
    have bound := Nat.lt_of_add_lt_add_left
      (Nat.lt_of_le_of_lt (Nat.le_of_eq pos.symm) lt)
    (congrArg (append x (constant b m))
      (show (⟨i,lt⟩ : Fin (n+m)) = ⟨n+j,Nat.add_lt_add_left bound n⟩
        from Fin.ext pos)).trans (append_right x (constant b m) j bound)

variable (M : Machine Q Γ)

theorem suffix_cell (x : Word n) (b : Bool) (m i : Nat) :
    (Pad.start M (M.code b) x m).cells i = (M.load (append x (constant b m))).cells i :=
  let z := append x (constant b m)
  if low : i < n then
    have lt := Nat.lt_add_right m low
    (show (Pad.start M (M.code b) x m).cells i = M.code (x ⟨i,low⟩)
      from dite_eq_left low).trans
      ((congrArg M.code (append_left x (constant b m) ⟨i,low⟩).symm).trans
        (show (M.load z).cells i = M.code (z ⟨i,lt⟩) from dite_eq_left lt).symm)
  else
    have raw : (Pad.start M (M.code b) x m).cells i =
        if i < n+m then M.code b else M.blank := dite_eq_right low
    if lt : i < n+m then
      (raw.trans (ite_eq_left lt)).trans
        ((congrArg M.code (suffix_bit x b (Nat.le_of_not_lt low) lt).symm).trans
          (show (M.load z).cells i = M.code (z ⟨i,lt⟩) from dite_eq_left lt).symm)
    else
      (raw.trans (ite_eq_right lt)).trans
        (show (M.load z).cells i = M.blank from dite_eq_right lt).symm

theorem suffix_works (decides : M.Decides T V) (p : Nat → Nat) (b : Bool) :
    Pad.Works M (M.code b) p (fun n => T (n+p n)) (suffix V p b) :=
  fun n x =>
    let z := append x (constant b (p n))
    have initial : Pad.Prefix.Shadow id id (Pad.start M (M.code b) x (p n)) (M.load z) :=
      ⟨rfl,rfl,suffix_cell M x b (p n)⟩
    have ok : Pad.Prefix.Outcome M (M.after z (T (n+p n))) (V (n+p n) z) :=
      decides _ z
    Pad.Prefix.same_result (t := T (n+p n)) initial
      ((congrArg (fun A => Pad.Prefix.Outcome M A (V (n+p n) z))
        (Pad.Prefix.march_load M z (T (n+p n)))).mpr ok)

theorem suffix_in_p (ok : InP V) (len : Poly p) (b : Bool) :
    InP (suffix V p b) := by
  obtain ⟨_,_,B,_,time,correct⟩ := ok
  exact Pad.pullback B (B.code b) len (time.compose (Poly.variableN.add len))
    (suffix_works B correct p b)

def fixed (T : Nat → Nat) (b : Bool) : Family :=
  suffix (Lift.verifier (M₂ M) (T₂ T)) (fun n => n) b

theorem fixed_in_p (poly : Poly T) (decides : M.Decides T V) (b : Bool) :
    InP (fixed M T b) :=
  suffix_in_p (Lift.verifier_time (M₂ M) (Lift.clock_poly (Lift.clock_poly poly))
    (lifted_twice M poly decides)) Poly.variableN b

theorem fixed_increasing (poly : Poly T) (decides : M.Decides T V) (b : Bool) :
    ∀ n, Increasing (fixed M T b n) :=
  fun n x z h => Lift.accepted_later (M₂ M) (Lift.clock_poly (Lift.clock_poly poly))
    (lifted_twice M poly decides) x z (constant b n) h

theorem independent (poly : Poly T) (decides : M.Decides T V)
    (x : Word n) (y : Word (Lift.width n 0)) :
    Lift.verifier (M₂ M) (T₂ T) (Lift.width n 0 + Lift.width n 0)
      (append (Lift.encode x 0) y) ↔ H M T (Lift.width n 0) (Lift.encode x 0) :=
  (bit_congr (Lift.decode (M₂ M) (Lift.clock_poly (Lift.clock_poly poly))
    (lifted_twice M poly decides) x (m := 0) y)).trans (expose M poly decides x).symm

theorem fixed_matrix (poly : Poly T) (decides : M.Decides T V) (b : Bool) :
    HasMatrix (fixed M T b) :=
  fun k β =>
    have mat := matrix M poly decides k β
    have same : ∀ x y : Word k, fixed M T b (N k) (U β x y) ↔ H M T (N k) (U β x y) :=
      fun x y => independent M poly decides (W β x y) (constant b (N k))
    ⟨fun x y => (same x y).trans (mat.1 x y),
     fun x => (same x x).trans (mat.2.1 x),
     fun x y xy yx => mat.2.2 x y ((same x y).symm.trans xy) ((same y x).symm.trans yx)⟩

end PNP.Pure.Tape.Limit

#print axioms PNP.Pure.Tape.Limit.suffix_bit
#print axioms PNP.Pure.Tape.Limit.suffix_cell
#print axioms PNP.Pure.Tape.Limit.suffix_works
#print axioms PNP.Pure.Tape.Limit.suffix_in_p
#print axioms PNP.Pure.Tape.Limit.fixed_in_p
#print axioms PNP.Pure.Tape.Limit.fixed_increasing
#print axioms PNP.Pure.Tape.Limit.independent
#print axioms PNP.Pure.Tape.Limit.fixed_matrix
