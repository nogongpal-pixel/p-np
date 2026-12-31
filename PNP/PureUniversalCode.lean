import PNP.PureUniversalCheck
import PNP.PureTableau
import PNP.PurePack

/-!
# Interpretation of the fixed record language on padded inputs

The intended source verifier is run for L steps, where L includes
the header and padding. If it already halted on all sources and
certificates within this many steps, the answers are unchanged.
-/

namespace PNP.Pure.Tape.Universal

variable {Q Γ : Type} (M : Machine Q Γ) {R n m : Nat} {F G V : Family} {T : Nat → Nat}

def encoded (M : Machine Q Γ) (R : Nat) (x : Word n) (m : Nat) :=
  language (packLength R n m) (pack R (Index.describe M) x m)

theorem bounded_iff (hr : 2 ≤ R) (hs : M.states.length ≤ R) (ha : M.symbols.length ≤ R)
    (x : Word n) (hm : 0 < m) :
    encoded M R x m ↔
      ∃ y : Word n, M.result (append x y) (packLength R n m) = true := by
  let d := Index.describe M
  let L := packLength R n m
  constructor
  · rintro ⟨p,pass⟩
    have shape := pack_shape R d x m p hr hm
    obtain ⟨program,src⟩ := pack_data R d x m p
    exact ⟨_,tableau_sound M shape.2.2.2.1 hr shape.2.2.1 hs ha x _ program src
      ((check_iff shape).mp pass)⟩
  · rintro ⟨y,yes⟩
    have valid := pack_shape R d x m (fun _ => false) hr hm
    obtain ⟨T,real⟩ := tableau_complete M valid.2.2.2.1 hr valid.2.2.1 hs ha x y yes
    obtain ⟨program,src⟩ := pack_data R d x m (tile L T)
    exact ⟨tile L T,(check_iff (pack_shape R d x m _ hr hm)).mpr
      (real _ program src (written_tile R L _ T))⟩

def padding (T : Nat → Nat) (n : Nat) := T (n+n)+1

theorem padding_poly (poly : Poly T) : Poly (padding T) :=
  (poly.compose (Poly.variableN.add Poly.variableN)).add (.constant 1)

theorem packed_answer (dec : M.Decides T V) (x y : Word n) (R : Nat) :
    V (n+n) (append x y) ↔
      M.result (append x y) (packLength R n (padding T n)) = true := by
  have t : T (n+n) ≤ packLength R n (padding T n) :=
    Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_add_left _ n) (pack_bound R _ _))
  have same := M.stable (append x y) (dec _ _).1 t
  exact (dec _ _).2.trans (bit_congr (congrArg M.accept same.symm))

def Includes (G : Family) (R : Nat) (d : Index.Description) (g : Nat → Nat) :=
  ∀ n (x : Word n), G n x ↔ language (packLength R n (g n)) (pack R d x (g n))

theorem includes (dec : M.Decides T V)
    (spec : ∀ n (x : Word n), G n x ↔ ∃ y : Word n, V (n+n) (append x y))
    (hr : 2 ≤ R) (hs : M.states.length ≤ R) (ha : M.symbols.length ≤ R) :
    Includes G R (Index.describe M) (padding T) := by
  intro n x
  have enc := bounded_iff M hr hs ha x (m := padding T n) (Nat.zero_lt_succ _)
  exact (spec n x).trans (Iff.trans
    ⟨fun ok => ok.elim fun y yes => ⟨y,(packed_answer M dec x y R).mp yes⟩,
     fun ok => ok.elim fun y yes => ⟨y,(packed_answer M dec x y R).mpr yes⟩⟩ enc.symm)

theorem linear_code (v : Window.AtWidth G (fun n => n)) :
    ∃ R d g, Poly g ∧ Poly (fun n => packLength R n (g n)) ∧ Includes G R d g := by
  obtain ⟨V,⟨Q,Γ,A,t,poly,dec⟩,h⟩ := v
  let R := A.states.length + A.symbols.length + 2
  have cap : A.states.length + A.symbols.length ≤ R := Nat.le_add_right _ _
  have cost := padding_poly poly
  exact ⟨R,_,_,cost,packLength_poly cost R,includes A dec h (Nat.le_add_left _ _)
    (Nat.le_trans (Nat.le_add_right _ _) cap) (Nat.le_trans (Nat.le_add_left _ _) cap)⟩

variable {d : Index.Description} {g : Nat → Nat}

theorem Includes.in_p (h : Includes G R d g) (poly : Poly g) (p : InP language) : InP G :=
  Transfer.change_family (pack_in_p R d poly p) h

theorem Includes.small (h : Includes G R d g) (poly : Poly g) (p : Small language) : Small G := by
  obtain ⟨S,s,all⟩ := pack_small R d poly p
  refine ⟨S,s,fun n => ?_⟩
  obtain ⟨c,le,ok⟩ := all n
  exact ⟨c,le,fun x => (h n x).trans (ok x)⟩

end PNP.Pure.Tape.Universal

#print axioms PNP.Pure.Tape.Universal.bounded_iff
#print axioms PNP.Pure.Tape.Universal.padding_poly
#print axioms PNP.Pure.Tape.Universal.packed_answer
#print axioms PNP.Pure.Tape.Universal.includes
#print axioms PNP.Pure.Tape.Universal.linear_code
#print axioms PNP.Pure.Tape.Universal.Includes.in_p
#print axioms PNP.Pure.Tape.Universal.Includes.small
