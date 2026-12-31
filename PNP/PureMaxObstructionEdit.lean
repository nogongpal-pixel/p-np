import PNP.PurePeak
import PNP.PurePruneParity

/-!
# Finite changes to a fixed exponential-time language

The first two scans each cost at most delay (n+1). For c ≥ 1, the
replacement retains the exponent coefficient c and raises d by four
regardless of the size of the prefix table. No bound independent of b
on the cardinality of the control is asserted.
-/

namespace PNP.Pure.Tape.Peak.Obstruction

open TraceBound Universal Constant Pruning

variable {F G : Family} {n b c d : Nat} {Q Γ R Δ : Type}
variable {p t : Nat → Nat}

def At (F G : Family) (n : Nat) : Prop := ∀ x : Word n, F n x ↔ G n x

theorem At.symm (same : At F G n) : At G F n := fun x => (same x).symm

theorem At.loss (same : At F G n) (small : Loss G n) : Loss F n := by
  obtain ⟨w,ok,cost⟩ := small
  exact ⟨w,fun x => (same x).trans (ok x),cost⟩

theorem At.hardest (same : At F G n) (hard : Hardest G n) : Hardest F n :=
  fun w ok => hard w (fun x => (same x).symm.trans (ok x))

theorem value_agrees {x y : Word n} (same : Same x y) : value x = value y := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have tail := ih (x := fun i : Fin k => x i.succ)
      (y := fun i : Fin k => y i.succ) (fun i => same i.succ)
    have h := congr (congrArg TraceBound.push tail) (same ⟨0,Nat.zero_lt_succ k⟩)
    exact h

theorem finite_labels (b : Nat) :
    ∃ g, Lookup.Respects g ∧ ∀ n, n ≤ b → At (Lookup.bounded g b) maximal n := by
  have localTop : ∀ n, n < b+1 → ∃ f, ∃ s, Top n f s := by
    intro n _
    obtain ⟨s,_,f,h⟩ := optimum n
    exact ⟨f,s,h⟩
  obtain ⟨f,good⟩ := Gate.finite_select (fun _ => false) (b+1) localTop
  refine ⟨fun n x => f n (value x),fun n _ _ same => congrArg (f n) (value_agrees same),?_⟩
  intro n le x
  obtain ⟨_,h⟩ := good n (Nat.lt_succ_of_le le)
  exact ⟨fun a => (h.bit x).mpr a.2,fun a => ⟨le,(h.bit x).mp a⟩⟩

theorem negate (A : Machine Q Γ) (ok : A.Decides t F) :
    (inverted A).Decides t (fun n x => ¬F n x) := by
  intro n x
  obtain ⟨halt,answer⟩ := ok n x
  have state := congrArg Config.state (inverted_run A x (t n))
  have out : (inverted A).result x (t n) = !(A.result x (t n)) :=
    congrArg (inverted A).accept state
  refine ⟨(congrArg A.halted state).trans halt,?_⟩
  rw [out]
  refine Iff.trans ?_ (Window.invert_iff _).symm
  exact ⟨fun no yes => no (answer.mpr yes),fun no yes => no (answer.mp yes)⟩

theorem either (A : Machine Q Γ) (B : Machine R Δ) (a : A.Decides p F) (z : B.Decides t G) :
    (Constant.machine A B).Decides (fun n => delay (p n) + t n) (fun n x => F n x ∨ G n x) := by
  intro n x
  obtain ⟨stop,answer⟩ := a n x
  cases bit : A.result x (p n) with
  | true =>
    obtain ⟨halt,yes⟩ := accepted A B x stop bit (t n)
    exact ⟨halt,fun _ => yes,fun _ => Or.inl (answer.mpr bit)⟩
  | false =>
    have done := (rejected A B x stop bit).decides z (Nat.le_refl _)
    have no : ¬F n x := fun h => Bool.false_ne_true (bit.symm.trans (answer.mp h))
    exact ⟨done.1,fun h => done.2.mp (h.elim (fun f => (no f).elim) id),
      fun yes => Or.inr (done.2.mpr yes)⟩

def patched (F : Family) (b : Nat) : Family :=
  fun n x => (n ≤ b ∧ maximal n x) ∨ (b < n ∧ F n x)

theorem early (F : Family) (le : n ≤ b) : At (patched F b) maximal n :=
  fun _ => ⟨fun a => a.elim And.right (fun h => (Nat.not_lt_of_ge le h.1).elim),
    fun h => .inl ⟨le,h⟩⟩

theorem late (F : Family) (lt : b < n) : At (patched F b) F n :=
  fun _ => ⟨fun a => a.elim (fun h => (Nat.not_le_of_lt lt h.1).elim) And.right,
    fun h => .inr ⟨lt,h⟩⟩

theorem patch_machine (M : Machine Q Γ) (ok : M.Decides t F) (b : Nat) :
    ∃ (U V : Type) (N : Machine U V),
      N.Decides (fun n => delay (n+1)+(delay (n+1)+t n)) (patched F b) := by
  obtain ⟨g,resp,good⟩ := finite_labels b
  have first := Lookup.decides resp b
  have all := Lookup.decides (g := fun _ _ => true) (fun _ _ _ _ => rfl) b
  have other := negate _ (either _ _ all (negate M ok))
  have run := either _ _ first other
  refine ⟨_,_,Constant.machine (Lookup.machine g b) (inverted
    (Constant.machine (Lookup.machine (fun _ _ => true) b) (inverted M))),?_⟩
  intro n x
  refine ⟨(run n x).1,Iff.trans ?_ (run n x).2⟩
  constructor
  · intro h
    rcases h with ⟨le,yes⟩ | ⟨lt,yes⟩
    · exact .inl ((good n le x).mpr yes)
    · exact .inr (fun a => a.elim (fun v => Nat.not_le_of_lt lt v.1) (fun no => no yes))
  · intro h
    rcases h with yes | no
    · exact .inl ⟨yes.1,(good n yes.1 x).mp yes⟩
    · have large : b < n := Nat.lt_of_not_ge fun small => no (.inl ⟨small,rfl⟩)
      have yes : M.result x (t n) = true := by
        cases out : M.result x (t n) with
        | true => rfl
        | false => exact (no (.inr (fun f =>
            Bool.false_ne_true (out.symm.trans ((ok n x).2.mp f))))).elim
      exact .inr ⟨large,(ok n x).2.mpr yes⟩

end PNP.Pure.Tape.Peak.Obstruction

#print axioms PNP.Pure.Tape.Peak.Obstruction.At.symm
#print axioms PNP.Pure.Tape.Peak.Obstruction.At.loss
#print axioms PNP.Pure.Tape.Peak.Obstruction.At.hardest
#print axioms PNP.Pure.Tape.Peak.Obstruction.value_agrees
#print axioms PNP.Pure.Tape.Peak.Obstruction.finite_labels
#print axioms PNP.Pure.Tape.Peak.Obstruction.negate
#print axioms PNP.Pure.Tape.Peak.Obstruction.either
#print axioms PNP.Pure.Tape.Peak.Obstruction.early
#print axioms PNP.Pure.Tape.Peak.Obstruction.late
#print axioms PNP.Pure.Tape.Peak.Obstruction.patch_machine
