import PNP.PureTriples
import PNP.PurePadPullback
import PNP.PureTriangleLift
import PNP.PureWindowFixed

/-!
# A verifier that ignores a certificate of input length

Tag every bit of the combined word by a fixed label. On inputs of
length 2n the lift emits the first n bits, independently of the last
n bits. The existing triple packing and padding theorems transfer the
verifier back to ordinary binary strings.
-/

namespace PNP.Pure.Tape.Limit

open Window

variable {Q Γ : Type} {n i : Nat} {F : Family} {T : Nat → Nat}

def checked (M : Machine Q Γ) (T : Nat → Nat) : Family :=
  fun n x => Lift.verifier M T (Lift.width n 0) (Lift.encode x 0)

theorem fixed_tag (x : Word n) (h : i < n) :
    Lift.tag (Lift.stream (Lift.encode x 0)) (3*i) = Lift.symbol x i :=
  (Lift.cut_tag (Lift.line x) (Lift.full_tag (Nat.le_refl _) h)).trans (Lift.at_label _ _)

theorem input_bits (x y : Word n) :
    Same (Lift.takeWord
      (Lift.emitted (Lift.width (n+n) 0) (Lift.stream (Lift.encode (append x y) 0))) n) x :=
  fun j =>
    have lt := Nat.lt_add_right n j.isLt
    have fixed : Lift.symbol (append x y) j.val =
        Lift.fixed (append x y ⟨j.val,lt⟩) := dite_eq_left lt
    let right := Lift.stream (Lift.encode (append x y) 0)
      (Lift.minus (Lift.width (n+n) 0) (3*(j.val+1)))
    (congrArg (fun tag => Lift.select tag right)
      ((fixed_tag (append x y) lt).trans fixed)).trans
      ((Lift.fixed_read _ right).trans (append_left x y j))

variable (M : Machine Q Γ)

theorem checked_in_p (poly : Poly T) (decides : M.Decides T F) : InP (checked M T) := by
  obtain ⟨_,_,B,fill,_,bound,works⟩ :=
    Pad.triples (Lift.verifier_time M poly decides) (.constant 0)
  exact Pad.pullback B fill (.constant 0) bound works

theorem ignore (poly : Poly T) (decides : M.Decides T F) (x y : Word n) :
    checked M T (n+n) (append x y) ↔ F n x :=
  let z := Lift.encode (append x y) 0
  have len : Lift.width (n+n) 0 = 6*n+0 := Triangle.twice_eq n
  have read := (Lift.semantics M poly decides z (k := n) (d := 0) len
    (Nat.zero_lt_succ 5)).2
  have valid : ∀ j, 0 ≤ j → j < 0+n →
      Lift.valid (Lift.tag (Lift.stream z) (3*j)) = true :=
    fun _ _ lt =>
      have inside := Nat.lt_add_right n (Nat.lt_of_lt_of_eq lt (Nat.zero_add n))
      (congrArg Lift.valid (fixed_tag (append x y) inside)).trans (Lift.symbol_ok _ _)
  let endBit := Lift.finish M T (Lift.emitted (Lift.width (n+n) 0) (Lift.stream z)) n 0
  have clean := Lift.legal (Lift.stream z) endBit 0 n valid
  have output : endBit = M.result x (T n) :=
    Lift.result_eq M (input_bits x y) (T n)
  (bit_congr (read.trans (clean.trans output))).trans (decides n x).2.symm

theorem ignores_all (h : InP F) :
    ∃ V, InP V ∧ ∀ n (x y : Word n), V (n+n) (append x y) ↔ F n x := by
  obtain ⟨_,_,B,_,poly,ok⟩ := h
  exact ⟨checked B _,checked_in_p B poly ok,fun _ => ignore B poly ok⟩

theorem width_id (h : InP F) : AtWidth F (fun n => n) :=
  (ignores_all h).elim fun V hv =>
    ⟨V,hv.1,fun n x =>
      ⟨fun yes => ⟨fun _ => false,(hv.2 n x _).mpr yes⟩,
      fun any => any.elim fun y ok => (hv.2 n x y).mp ok⟩⟩

end PNP.Pure.Tape.Limit

#print axioms PNP.Pure.Tape.Limit.fixed_tag
#print axioms PNP.Pure.Tape.Limit.input_bits
#print axioms PNP.Pure.Tape.Limit.checked_in_p
#print axioms PNP.Pure.Tape.Limit.ignore
#print axioms PNP.Pure.Tape.Limit.ignores_all
#print axioms PNP.Pure.Tape.Limit.width_id
