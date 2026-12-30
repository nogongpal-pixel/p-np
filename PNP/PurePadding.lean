import PNP.PureDiagonal

/-!
# Every covered machine occurs at arbitrarily large indices

Padding varies the allowed depth of the syntax tree for a polynomial,
leaving the interpreted clock and the machine exactly unchanged.
An arbitrary involution may scatter the padded rows. A finite bound
on the image of the initial segment is enough to find a later copy.
-/

namespace PNP.Pure.Tape.Order

open PNP.Pure.Tape.Index Uniform

variable {π : Nat → Nat} {F : Family}

theorem diag_ge : ∀ n, n ≤ Tape.Index.diagonal n
  | 0 => Nat.le_refl _
  | n+1 => Nat.succ_le_succ (Nat.le_trans (diag_ge n) (Nat.le_add_right _ _))

theorem pack_ge (x y : Nat) : x ≤ pack x y :=
  Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_trans (diag_ge _) (Nat.le_add_right _ _))

def ceiling (π : Nat → Nat) : Nat → Nat
  | 0 => π 0
  | k+1 => ceiling π k + π (k+1)

theorem bounded (π : Nat → Nat) {i t : Nat} (le : i ≤ t) : π i ≤ ceiling π t := by
  induction t with
  | zero =>
    have eq := Nat.eq_zero_of_le_zero le
    subst i
    exact Nat.le_refl _
  | succ t ih =>
    rcases Nat.lt_or_eq_of_le le with low | last
    · exact Nat.le_trans (ih (Nat.le_of_lt_succ low)) (Nat.le_add_right _ _)
    · subst i
      exact Nat.le_add_left _ _

theorem arbitrarily_late (h : Preserves π) (row t : Nat) (time : Nat → Nat) (poly : Poly time) :
    ∃ i, t < i ∧ ∃ k, π i = pack row k ∧ clock k = time := by
  obtain ⟨a,e,depth⟩ := encoded_poly poly
  let u := a + (ceiling π t + 1)
  let k := pack u e
  let j := pack row k
  have room : ceiling π t < j :=
    Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (pack_ge _ _) (Nat.le_add_left _ _))
  have after : t < π j := Nat.lt_of_not_ge fun low =>
    Nat.not_le_of_lt room (Nat.le_trans (Nat.le_of_eq (h.1 j).symm) (bounded π low))
  exact ⟨π j,after,k,h.1 j,
    (with_pack u e expression).trans (depth u (Nat.le_add_right _ _))⟩

theorem late_coverage (h : Preserves π) (hf : InP F) (t : Nat) :
    ∃ i, t < i ∧ Good i ∧ ∀ n (x : Word n), F n x ↔ listing (π i) n x = true := by
  obtain ⟨Q,Γ,M,time,poly,decides⟩ := hf
  obtain ⟨i,late,k,eq,clockEq⟩ := arbitrarily_late h (machineCode M) t time poly
  have ctrl : control (π i) = describe M :=
    (congrArg control eq).trans (control_pack _ _)
  have bound : limit (π i) = time :=
    (congrArg limit eq).trans ((limit_pack _ _).trans clockEq)
  have ok : M.Decides (limit (π i)) F := bound.symm ▸ decides
  exact ⟨i,late,(h.2.2 i).mp
    ⟨⟨Q,Γ,M,ctrl⟩,fun n x => (stop_ok M ctrl x).trans (ok n x).1⟩,
    fun n x => (ok n x).2.trans (bit_congr (listing_ok M ctrl x).symm)⟩

theorem late_miss (h : Preserves π) (hf : InP F) (t : Nat) :
    ∃ n, t < n ∧ Good n ∧ ¬(diag π n (zeros n) ↔ F n (zeros n)) := by
  obtain ⟨n,late,ok,sol⟩ := late_coverage h hf t
  exact ⟨n,late,ok,fun eq => opposite _ (bool_agree (eq.trans (sol n _)))⟩

theorem not_uniformly_clocked (h : Preserves π) {S : Nat → Nat} (poly : Poly S) (t : Nat) :
    ∃ i, t < i ∧ Good i ∧ ∀ n, S n < limit (π i) n := by
  obtain ⟨i,late,k,eq,clockEq⟩ :=
    arbitrarily_late h (mark false) t _ (poly.add (Poly.constant 1))
  have gt : limit (π i) = fun n => S n + 1 :=
    (congrArg limit eq).trans ((limit_pack _ _).trans clockEq)
  have legalRow : Good (π i) := eq.symm ▸ legal false k
  exact ⟨i,late,(h.2.2 i).mp legalRow,fun n => Nat.lt_of_lt_of_eq (Nat.lt_succ_self _)
    (congrArg (fun f => f n) gt.symm)⟩

end PNP.Pure.Tape.Order

#print axioms PNP.Pure.Tape.Order.diag_ge
#print axioms PNP.Pure.Tape.Order.pack_ge
#print axioms PNP.Pure.Tape.Order.bounded
#print axioms PNP.Pure.Tape.Order.arbitrarily_late
#print axioms PNP.Pure.Tape.Order.late_coverage
#print axioms PNP.Pure.Tape.Order.late_miss
#print axioms PNP.Pure.Tape.Order.not_uniformly_clocked
