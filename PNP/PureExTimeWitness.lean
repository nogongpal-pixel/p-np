import PNP.PureExTimeClock
import PNP.PureTraceCone

/-!
# The same timed machine witnesses the entire prefix cone

The time bound applies to all binary words. The lower bound only
concerns words starting with the designated machine header. Its
threshold can depend on the size of that header.
-/

namespace PNP.Pure.Tape.TraceBound.ExTime

open PNP.Pure.Tape.Universal

variable {Q Γ : Type} {M : Machine Q Γ} {d H C n : Nat}

def TimedCone (d H C : Nat) : Prop :=
  ∃ (U V : Type) (A : Machine U V) (R N : Nat),
    Timed A d H C ∧ Legal A R ∧ headSize R ≤ N ∧ H ≤ N ∧
      ∀ n, N ≤ n → ∀ x : Word n, Starts (code A R) x →
        Lower A R x (2^((n+n)/d))

theorem opposition (h : Timed M d H C) (hn : H ≤ n) (x : Word n) :
    M.halted (M.after (fullInput x) (2^n)).state = true ∧
      (Accepts M x ↔ ¬Reports x (2^((n+n)/d))) := by
  have out := h.2 (n+n) (Nat.le_trans hn (Nat.le_add_right _ _)) (fullInput x)
  rw [half_double] at out
  have eq := query_spec x (m := 2^((n+n)/d)) (Nat.pow_pos (Nat.zero_lt_succ _))
  exact ⟨out.1,out.2.symm.trans
    ⟨fun no yes => no (eq.mpr yes),fun no yes => no (eq.mp yes)⟩⟩

theorem against (h : Timed M d H C) : Against (fun n => 2^((n+n)/d)) :=
  ⟨Q,Γ,M,H,fun _ hn x => (opposition h hn x).2⟩

theorem witness (h : Timed M d H C) : TimedCone d H C := by
  let r := M.states.length + M.symbols.length + 2
  have legal : Legal M r := ⟨Nat.le_add_left _ _,
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _),
    Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)⟩
  obtain ⟨u,large⟩ := Balance.eventual (Poly.variableN.add .variableN)
  have enough : H ≤ headSize r + (H+u) :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  refine ⟨Q,Γ,M,r,headSize r + (H+u),h,legal,Nat.le_add_right _ _,enough,?_⟩
  intro n hn x start
  have past := Nat.le_trans (Nat.le_add_left _ _) hn
  have size := fits_prefix legal (large n (Nat.le_trans (Nat.le_add_left _ _) past)) start
  exact direct_conflict M size start (opposition h (Nat.le_trans enough hn) x).2

theorem forget (h : TimedCone d H C) : Cone (fun n => 2^((n+n)/d)) := by
  obtain ⟨U,V,A,R,N,_,legal,room,_,all⟩ := h
  exact ⟨U,V,A,R,N,legal,room,all⟩

end PNP.Pure.Tape.TraceBound.ExTime

#print axioms PNP.Pure.Tape.TraceBound.ExTime.opposition
#print axioms PNP.Pure.Tape.TraceBound.ExTime.against
#print axioms PNP.Pure.Tape.TraceBound.ExTime.witness
#print axioms PNP.Pure.Tape.TraceBound.ExTime.forget
