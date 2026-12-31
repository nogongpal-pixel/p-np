import PNP.PureTraceCompact

/-!
# Polynomial clocks in the diagonal cone

The language Question is independent of the chosen cap. For each
positive polynomial cap one fixed polynomial-time machine suffices.
-/

namespace PNP.Pure.Tape.TraceBound

open PNP.Pure.Tape.Universal

variable {Q Γ : Type} {g : Nat → Nat}

def Timely (M : Machine Q Γ) :=
  ∃ T : Nat → Nat, Poly T ∧ ∀ n (x : Word n), M.halted (M.after x (T n)).state = true

def PolyCone (s : Nat → Nat) :=
  ∃ (Q Γ : Type) (M : Machine Q Γ) (R H : Nat), Timely M ∧ Legal M R ∧ headSize R ≤ H ∧
    ∀ n, H ≤ n → ∀ x : Word n, Starts (code M R) x → Lower M R x (s n)

theorem PolyCone.cone (h : PolyCone g) : Cone g := by
  obtain ⟨Q,Γ,M,R,H,_,rest⟩ := h
  exact ⟨Q,Γ,M,R,H,rest⟩

theorem timed_polynomials (quick : InP Question) (len : Poly g) (pos : ∀ n, 0 < g n) :
    PolyCone (fun n => g (n+n)) := by
  obtain ⟨U,V,A,T,cost,works⟩ := Transfer.preimage_p quick len
  obtain ⟨H,late⟩ := Balance.eventual (cost.compose (Poly.variableN.add .variableN))
  obtain ⟨J,enough⟩ := Balance.eventual (Poly.variableN.add .variableN)
  let M := opposite A
  let R := M.states.length + M.symbols.length + 2
  have legal : Legal M R := ⟨Nat.le_add_left _ _,
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _),
    Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)⟩
  have timely : Timely M := ⟨T,cost,fun n x =>
    (congrArg (fun c : Config U V => A.halted c.state) (opposite_after A x _)).trans
      (works n x).1⟩
  refine ⟨U,V,M,R,headSize R + (H+J),timely,legal,Nat.le_add_right _ _,?_⟩
  intro n hn x start
  have both := Nat.le_trans (Nat.le_add_left _ _) hn
  have size := enough n (Nat.le_trans (Nat.le_add_left _ _) both)
  have time := late n (Nat.le_trans (Nat.le_add_right _ _) both)
  apply direct_conflict M (fits_prefix legal size start) start
  exact (opposite_answer A works (fullInput x) time).trans
    ⟨fun no yes => no ((query_spec x (pos _)).mpr yes),
     fun no yes => no ((query_spec x (pos _)).mp yes)⟩

theorem Hard.mono {n R s b : Nat} {x : Word n} (h : Hard x R s) (le : b ≤ s) :
    Hard x R b := fun p ok => Nat.lt_of_le_of_lt le (h p ok)

theorem PolyCone.mono {f g : Nat → Nat} (h : PolyCone g) (le : ∀ n, f n ≤ g n) :
    PolyCone f := by
  obtain ⟨Q,Γ,M,R,H,timely,legal,room,every⟩ := h
  refine ⟨Q,Γ,M,R,H,timely,legal,room,?_⟩
  intro n hn x start
  have hard := every n hn x start
  exact ⟨hard.1,hard.2.1,hard.2.2.mono (le n)⟩

def linear (n : Nat) := n + 12*(n+1)

theorem linear_poly : Poly linear :=
  .add .variableN (.mul (.constant 12) (.add .variableN (.constant 1)))

theorem timed_linear (quick : InP Question) : PolyCone linear := by
  have pos : ∀ n, 0 < linear n := fun n =>
    Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.zero_lt_succ 11) (Nat.zero_lt_succ n))
      (Nat.le_add_left _ _)
  apply (timed_polynomials quick linear_poly pos).mono
  intro n
  have le := Nat.le_add_right n n
  exact Nat.add_le_add le (Nat.mul_le_mul_left 12 (Nat.succ_le_succ le))

theorem timed_linear_collapse (cert : SecondLevel Question) (eq : PeqNP) : PolyCone linear :=
  timed_linear (collapse eq cert)

end PNP.Pure.Tape.TraceBound

#print axioms PNP.Pure.Tape.TraceBound.PolyCone.cone
#print axioms PNP.Pure.Tape.TraceBound.timed_polynomials
#print axioms PNP.Pure.Tape.TraceBound.Hard.mono
#print axioms PNP.Pure.Tape.TraceBound.PolyCone.mono
#print axioms PNP.Pure.Tape.TraceBound.linear_poly
#print axioms PNP.Pure.Tape.TraceBound.timed_linear
#print axioms PNP.Pure.Tape.TraceBound.timed_linear_collapse
