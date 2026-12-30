import PNP.PureWindow

/-!
# A bounded code for each finite verifier window

A fresh machine can be chosen on every window. For a fixed frame and
a fixed certificate polynomial, every choice is represented among one
finite set of codes. No decision procedure for eventual validity of
a code is required.
-/

namespace PNP.Pure.Tape.Window

open PNP.Pure.Tape.Index

variable {F : Family} {q : Nat → Nat} {b t i : Nat} {r : Frame}

def Admissible (i b : Nat) :=
  (∃ (Q Γ : Type) (M : Machine Q Γ), control i = describe M) ∧
  ∀ n, n ≤ b → ∀ x : Word n, (control i).stopped x (limit i n) = true

def sectionFamily (i : Nat) : Family := fun n x => npListing i n x = true

def FitsCode (i b : Nat) (F : Family) :=
  Admissible (verifier i) b ∧ Agree F (sectionFamily i) b

theorem Admissible.shrink (ok : Admissible i b) (le : t ≤ b) : Admissible i t :=
  ⟨ok.1,fun n h => ok.2 n (Nat.le_trans h le)⟩

theorem FitsCode.shrink (ok : FitsCode i b F) (le : t ≤ b) : FitsCode i t F :=
  ⟨ok.1.shrink le,fun n h => ok.2 n (Nat.le_trans h le)⟩

theorem representative (r : Frame) {q : Nat → Nat} (len : Poly q) :
    ∃ B, ∀ b F, NFit r q b F → ∃ i, i ≤ B ∧ limit i = q ∧ FitsCode i b F := by
  obtain ⟨k,clockEq⟩ := clock_complete r.bound
  obtain ⟨l,widthEq⟩ := clock_complete len
  obtain ⟨C,upper⟩ := fixed_clock_bound r.cap k
  refine ⟨pack C l,?_⟩
  intro b F fit
  obtain ⟨Q,Γ,M,bounded,stops,valid⟩ := fit
  let j := pack (machineCode M) k
  have ctrl : control j = describe M := control_pack _ _
  have clockJ : limit j = r.time := (limit_pack _ _).trans clockEq
  have legal : Admissible j b := by
    refine ⟨⟨Q,Γ,M,ctrl⟩,?_⟩
    intro n low x
    refine (stop_ok _ ctrl x).trans ?_
    rw [clockJ]
    exact stops n (Nat.le_trans low (Nat.le_add_right _ _)) x
  have agree : ∀ n (x : Word n), listing j n x = M.result x (r.time n) :=
    fun n x => (listing_ok _ ctrl x).trans (congrArg (M.result x) (congrArg (fun f => f n) clockJ))
  refine ⟨pack j l,pack_mono (upper Q Γ M bounded.1 bounded.2) (Nat.le_refl _),
    (limit_pack _ _).trans widthEq,?_,?_⟩
  · rw [verifier_pack]
    exact legal
  · intro n low x
    exact (valid n low x).trans <| Iff.trans
      ⟨fun yes => yes.elim fun y hy => ⟨y,(agree _ _).trans hy⟩,
       fun yes => yes.elim fun y hy => ⟨y,(agree _ _).symm.trans hy⟩⟩
      (np_pack j widthEq x).symm

theorem stable_true {a : Bool} (h : ¬ ¬ a = true) : a = true :=
  match Bool.decEq a true with
  | .isTrue yes => yes
  | .isFalse no => False.elim (h no)

/-- A semantically invalid code lacks a finite prefix, up to double negation. -/
theorem validity {i : Nat} (h : ∀ t, ¬ ¬ Admissible i t) : ¬ ¬ Good i :=
  fun bad => h 0 fun first => bad
    ⟨first.1,fun n x => stable_true fun no => h n fun now =>
      no (now.2 n (Nat.le_refl _) x)⟩

theorem compatible (lab : ∀ n, Labelled (F n)) (h : ∀ t, ¬ ¬ FitsCode i t F) :
    ∀ n (x : Word n), F n x ↔ npListing i n x = true :=
  fun n x =>
    ⟨fun yes => stable_true fun no => h n fun now => no ((now.2 n (Nat.le_refl _) x).mp yes),
     fun yes => Uniform.stable_label (lab n) x fun no =>
       h n fun now => no ((now.2 n (Nat.le_refl _) x).mpr yes)⟩

theorem admissible_of_fits (h : ∀ t, ¬ ¬ FitsCode i t F) : ¬ ¬ GoodNP i :=
  validity (i := verifier i) fun t hno => h t fun now => hno now.1

end PNP.Pure.Tape.Window

#print axioms PNP.Pure.Tape.Window.Admissible.shrink
#print axioms PNP.Pure.Tape.Window.FitsCode.shrink
#print axioms PNP.Pure.Tape.Window.representative
#print axioms PNP.Pure.Tape.Window.stable_true
#print axioms PNP.Pure.Tape.Window.validity
#print axioms PNP.Pure.Tape.Window.compatible
#print axioms PNP.Pure.Tape.Window.admissible_of_fits
