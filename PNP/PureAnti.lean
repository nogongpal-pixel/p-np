import PNP.PureAntiShield

/-!
# A fixed NP language versus a local protection property

The lower bound for Local machines has no clock parameter. A blanket
assumption about all polynomial-time machines is false. An existential
normalization principle for languages would suffice for separation,
but is not proved here. Its specialization to the fixed language is
equivalent to the missing lower bound itself.
-/

namespace PNP.Pure.Tape.TraceBound.Anti

open Universal

def HasLocal (F : Family) :=
  ∃ (Q Γ : Type) (M : Machine Q Γ) (p : Nat → Nat), M.Decides p F ∧ Local M

def Normalization := ∀ F : Family, InP F → HasLocal F

theorem restricted : InNP fixed ∧ ¬HasLocal fixed := by
  refine ⟨fixed_np,?_⟩
  rintro ⟨_,_,_,_,ok,prop⟩
  exact no_local ok prop

theorem conditional (h : Normalization) : ¬PeqNP :=
  fun eq => restricted.2 (h fixed ((eq fixed).mpr restricted.1))

theorem specialized : (InP fixed → HasLocal fixed) ↔ ¬InP fixed :=
  ⟨fun h fast => restricted.2 (h fast),fun no fast => (no fast).elim⟩

theorem not_automatic :
    ¬∀ (Q Γ : Type) (M : Machine Q Γ), Timely M → Local M :=
  fun all => hard_empty.2.2 (all _ _ Probe.machine Probe.timely)

def trivial : Machine Unit (Option Bool) where
  states := [()]
  symbols := [none,some false,some true]
  allStates := fun _ => .head _
  allSymbols := fun
    | none => .head _
    | some false => .tail _ (.head _)
    | some true => .tail _ (.tail _ (.head _))
  stateEq := inferInstance
  symbolEq := inferInstance
  start := ()
  blank := none
  code := some
  distinct := fun eq => Bool.false_ne_true (Option.some.inj eq)
  nonblank := fun _ eq => nomatch eq
  rule := fun q a => ⟨q,a,.stay⟩
  accept := fun _ => false
  halted := fun _ => true
  absorbing := fun _ _ _ => rfl

theorem trivial_decides : trivial.Decides (fun _ => 0) (fun _ _ => False) :=
  fun _ _ => ⟨rfl,False.elim,Bool.false_ne_true⟩

theorem trivial_local : Local trivial := by
  have legal : Legal trivial 3 := ⟨by decide,by decide,by decide⟩
  let x := code trivial 3
  have read : Starts (code trivial 3) x := ⟨Nat.le_refl _,fun _ _ => rfl⟩
  have room := Nat.le_trans (legal_long legal read) (Nat.le_add_right _ (headSize 3))
  refine ⟨3,legal,fun _ => ⟨_,x,read,0,[],(fun _ hit => nomatch hit),
    Nat.le_trans (by decide : 1 ≤ 8) room,?_⟩⟩
  rintro ⟨_,_,_,_,_,_,_,_,yes,_⟩
  exact Bool.false_ne_true yes

theorem same_language :
    ∃ F : Family, InP F ∧ HasLocal F ∧
      ∃ (Q Γ : Type) (M : Machine Q Γ) (p : Nat → Nat),
        Poly p ∧ M.Decides p F ∧ ¬Local M :=
  ⟨_,⟨_,_,trivial,_,.constant 0,trivial_decides⟩,⟨_,_,trivial,_,trivial_decides,trivial_local⟩,
    _,_,Probe.machine,_,Probe.clock_poly,Probe.decides_empty,hard_empty.2.2⟩

theorem one_prefix {Q Γ : Type} {M : Machine Q Γ} {p : Nat → Nat} {R : Nat}
    (legal : Legal M R) (ok : M.Decides p fixed) :
    RejectPrefix M R ∧ ∀ n, ∀ x : Word n, Starts (code M R) x →
      n+n < p n ∧
      (∀ u, u ≤ n+n →
        Escape (Jump M) (M.after x u).state (CanStay M) M.states.length) ∧
      (∀ u, ∀ J : List Nat, n+n ∉ J → u + M.symbols.length ^ J.length ≤ n+n →
        Deviates M x u (n+n) J) :=
  ⟨rejects_prefix legal ok,fun _ x start =>
    ⟨clock_lower M legal start (ok _ x),
     fun _ early => control_path M legal start (ok _ x) early,
     fun _ _ free le => positive_path legal start (ok _ x) free le⟩⟩

end PNP.Pure.Tape.TraceBound.Anti

#print axioms PNP.Pure.Tape.TraceBound.Anti.restricted
#print axioms PNP.Pure.Tape.TraceBound.Anti.conditional
#print axioms PNP.Pure.Tape.TraceBound.Anti.specialized
#print axioms PNP.Pure.Tape.TraceBound.Anti.not_automatic
#print axioms PNP.Pure.Tape.TraceBound.Anti.trivial_decides
#print axioms PNP.Pure.Tape.TraceBound.Anti.trivial_local
#print axioms PNP.Pure.Tape.TraceBound.Anti.same_language
#print axioms PNP.Pure.Tape.TraceBound.Anti.one_prefix
