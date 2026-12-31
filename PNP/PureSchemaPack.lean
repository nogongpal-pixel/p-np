import PNP.PureSchemaCheck

/-!
# Correct encodings satisfy the extra bound

One padding triple suffices. The new and old checks agree on every
certificate for an intended packet. No further machine transition or
circuit gate is needed in the source word transformation.
-/

namespace PNP.Pure.Tape.Universal.Strict

variable {Q Γ : Type} {R n m : Nat} {G V : Family} {T : Nat → Nat}

theorem pack_shape (R : Nat) (d : Index.Description) (x : Word n) (m : Nat)
    (y : Word (certSize (packLength R n m))) (hr : 2 ≤ R) (hm : 0 < m) :
    Shape (append (pack R d x m) y) (packLength R n m) R n :=
  ⟨Universal.pack_shape R d x m y hr hm,
    Nat.add_le_add_left (Nat.mul_le_mul_left 3 (Nat.add_le_add_left hm n)) _⟩

theorem pack_agrees (hr : 2 ≤ R) (hm : 0 < m) (d : Index.Description) (x : Word n) :
    language (packLength R n m) (pack R d x m) ↔
      Universal.language (packLength R n m) (pack R d x m) :=
  ⟨language_implies, fun h => h.elim fun y ok =>
    ⟨y, (check_agrees (pack_shape R d x m y hr hm)).mpr ok⟩⟩

theorem bounded_iff (M : Machine Q Γ) (hr : 2 ≤ R) (hs : M.states.length ≤ R)
    (ha : M.symbols.length ≤ R) (x : Word n) (hm : 0 < m) :
    language (packLength R n m) (pack R (Index.describe M) x m) ↔
      ∃ y : Word n, M.result (append x y) (packLength R n m) = true :=
  (pack_agrees hr hm _ x).trans (Universal.bounded_iff M hr hs ha x hm)

def Includes (G : Family) (R : Nat) (d : Index.Description) (g : Nat → Nat) :=
  ∀ n (x : Word n), G n x ↔ language (packLength R n (g n)) (pack R d x (g n))

theorem includes (M : Machine Q Γ) (dec : M.Decides T V)
    (spec : ∀ n (x : Word n), G n x ↔ ∃ y : Word n, V (n+n) (append x y))
    (hr : 2 ≤ R) (hs : M.states.length ≤ R) (ha : M.symbols.length ≤ R) :
    Includes G R (Index.describe M) (padding T) :=
  fun n x => (Universal.includes M dec spec hr hs ha n x).trans
    (pack_agrees hr (Nat.zero_lt_succ _) _ x).symm

theorem linear_code (v : Window.AtWidth G (fun n => n)) :
    ∃ R d g, Poly g ∧ Poly (fun n => packLength R n (g n)) ∧ Includes G R d g := by
  obtain ⟨V, ⟨_, _, M, T, poly, dec⟩, spec⟩ := v
  let R := M.states.length + M.symbols.length + 2
  have cap : M.states.length + M.symbols.length ≤ R := Nat.le_add_right _ _
  have cost := padding_poly poly
  exact ⟨R, _, _, cost, packLength_poly cost R, includes M dec spec (Nat.le_add_left _ _)
    (Nat.le_trans (Nat.le_add_right _ _) cap) (Nat.le_trans (Nat.le_add_left _ _) cap)⟩

variable {d : Index.Description} {g : Nat → Nat}

theorem Includes.in_p (h : Includes G R d g) (poly : Poly g) (p : InP language) : InP G :=
  Transfer.change_family (pack_in_p R d poly p) h

theorem Includes.small (h : Includes G R d g) (poly : Poly g) (p : Small language) : Small G := by
  obtain ⟨S, size, all⟩ := pack_small R d poly p
  refine ⟨S, size, fun n => ?_⟩
  obtain ⟨c, le, ok⟩ := all n
  exact ⟨c, le, fun x => (h n x).trans (ok x)⟩

theorem complete : Universal.Complete language := by
  refine ⟨language_np, fun F np => ?_⟩
  obtain ⟨H, _, target, _, _, _, uniform, circuit⟩ := Transfer.transfer np
  obtain ⟨r, d, g, poly, _, code⟩ := linear_code target.1
  exact ⟨fun fast => uniform (code.in_p poly fast), fun small => circuit (code.small poly small)⟩

theorem equality_iff : PeqNP ↔ InP language := complete.equality

theorem separation_iff : ¬PeqNP ↔ ¬InP language :=
  ⟨fun h p => h (equality_iff.mpr p), fun h e => h (equality_iff.mp e)⟩

theorem circuit_iff : (∃ G, InNP G ∧ ¬Small G) ↔ ¬Small language := complete.circuit

end PNP.Pure.Tape.Universal.Strict

#print axioms PNP.Pure.Tape.Universal.Strict.pack_shape
#print axioms PNP.Pure.Tape.Universal.Strict.pack_agrees
#print axioms PNP.Pure.Tape.Universal.Strict.bounded_iff
#print axioms PNP.Pure.Tape.Universal.Strict.includes
#print axioms PNP.Pure.Tape.Universal.Strict.linear_code
#print axioms PNP.Pure.Tape.Universal.Strict.Includes.in_p
#print axioms PNP.Pure.Tape.Universal.Strict.Includes.small
#print axioms PNP.Pure.Tape.Universal.Strict.complete
#print axioms PNP.Pure.Tape.Universal.Strict.equality_iff
#print axioms PNP.Pure.Tape.Universal.Strict.separation_iff
#print axioms PNP.Pure.Tape.Universal.Strict.circuit_iff
