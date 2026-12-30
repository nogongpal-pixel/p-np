import PNP.PureZeroOrder
import PNP.PureWindowGap
import PNP.PurePrefix

/-!
# Why the verifier cap must be fixed across windows

The witness width is zero and the common clock is n+1. When the cap at b
is b+4, every length language has an exact local realization with three
tape symbols. One such language and its complement both defeat every
fixed frame on every sufficiently large window.

Here the diagonal disagrees even with codes that never become valid.
This lets us obtain actual finite cutoffs without a double negation.
-/

namespace PNP.Pure.Tape.Window.Loose

open PNP.Pure.Tape.Uniform.Prefix
open PNP.Pure.Tape.Order

variable {F G : Family} {T : Nat → Bool} {m b k : Nat}

def linear (k : Nat) : Frame :=
  ⟨k,fun n => n+1,Poly.variableN.add (.constant 1)⟩

def Realized (F : Family) (m b : Nat) :=
  ∃ (Q Γ : Type) (M : Machine Q Γ),
    M.states.length = m+4 ∧ M.symbols.length = 3 ∧
    (∀ n (x : Word n),
      (∀ t, t < n+1 → M.halted (M.after x t).state = false) ∧
      M.halted (M.after x (n+1)).state = true) ∧
    Decides M (linear (m+4)) b F

theorem from_prefix (T : Nat → Bool) (m b : Nat)
    (blank : ∀ n, m < n → n ≤ b → T n = false) : Realized (language T) m b := by
  obtain ⟨M,count,letters,stops,ok⟩ := finite_agreement T m
  refine ⟨_,_,M,count,letters,fun n x => ⟨(ok n x).1,(stops n x).1⟩,?_⟩
  intro n le x
  apply bit_congr
  exact (Nat.lt_or_ge m n).elim
    (fun lt => (blank n lt le).trans ((ok n x).2.2 lt).symm)
    (fun small => ((ok n x).2.1 small).symm)

theorem Realized.fit (h : Realized F m b) (size : m+4 ≤ k) :
    NFit (linear k) (fun _ => 0) b F := by
  obtain ⟨Q,Γ,M,count,letters,stops,ok⟩ := h
  have three : 3 ≤ m+4 := Nat.le_trans (Nat.le_succ 3) (Nat.le_add_left _ _)
  exact zero_iff.mpr ⟨Q,Γ,M,⟨Nat.le_trans (Nat.le_of_eq count) size,
    Nat.le_trans (Nat.le_of_eq letters) (Nat.le_trans three size)⟩,
    fun n _ x => (stops n x).2,ok⟩

theorem Realized.compl (h : Realized F m b) : Realized (Order.complement F) m b := by
  obtain ⟨Q,Γ,M,count,letters,stops,ok⟩ := h
  let a := fun q => !(M.accept q)
  let N : Machine Q Γ := {M with accept := a}
  have eq : ∀ {n} (x : Word n) (t : Nat), (N.after x t).state = (M.after x t).state :=
    fun x t => congrArg Config.state (Uniform.relabel M a x t)
  refine ⟨Q,Γ,N,count,letters,fun n x =>
    ⟨fun t lt => (congrArg M.halted (eq x t)).trans ((stops n x).1 t lt),
     (congrArg M.halted (eq x _)).trans (stops n x).2⟩,?_⟩
  intro n le x
  have flip : ∀ z : Bool, (¬z = true) ↔ (!z) = true
    | false => ⟨fun _ => rfl,fun _ e => nomatch e⟩
    | true => ⟨fun no => False.elim (no rfl),fun e => nomatch e⟩
  exact Iff.trans (b := ¬ M.result x (n+1) = true)
    ⟨fun no e => no ((ok n le x).mpr e),fun no e => no ((ok n le x).mp e)⟩
    ((flip _).trans (bit_congr (congrArg a (eq x _)).symm))

def Every (F : Family) :=
  ∀ b, Realized F b b ∧ NFit (linear (b+4)) (fun _ => 0) b F

theorem every (T : Nat → Bool) : Every (language T) ∧ Every (Order.complement (language T)) :=
  have ok : ∀ b, Realized (language T) b b :=
    fun b => from_prefix T b b fun _ lt le => False.elim (Nat.not_lt_of_ge le lt)
  ⟨fun b => ⟨ok b,(ok b).fit (Nat.le_refl _)⟩,
   fun b => ⟨(ok b).compl,(ok b).compl.fit (Nat.le_refl _)⟩⟩

/-- Both signs occur arbitrarily late against every row of the NP table. -/
def TwoSided (T : Nat → Bool) :=
  ∀ i t, (∃ n, t ≤ n ∧ T n ≠ answers i n) ∧ (∃ n, t ≤ n ∧ T n = answers i n)

def Misses (F : Family) :=
  ∀ i t, ∃ n, t ≤ n ∧ ¬(F n (Uniform.zeros n) ↔ sectionFamily i n (Uniform.zeros n))

theorem TwoSided.misses (h : TwoSided T) :
    Misses (language T) ∧ Misses (Order.complement (language T)) := by
  constructor
  · intro i t
    obtain ⟨n,le,diff⟩ := (h i t).1
    exact ⟨n,le,fun same => diff (bool_agree same)⟩
  · intro i t
    obtain ⟨n,le,eq⟩ := (h i t).2
    refine ⟨n,le,?_⟩
    intro same
    have bad : (¬ T n = true) ↔ T n = true := same.trans (bit_congr eq.symm)
    have no : ¬ T n = true := fun yes => bad.mpr yes yes
    exact no (bad.mp no)

theorem Misses.not_eventually (h : Misses F) : NotEventually F := by
  intro G np t
  obtain ⟨i,spec⟩ := Tape.Index.covers_np np
  obtain ⟨n,le,diff⟩ := h i t
  exact ⟨n,le,fun same => diff (same.trans (spec n _))⟩

theorem Misses.outside (h : Misses F) : ¬InNP F := outside_np h.not_eventually

theorem Misses.cutoff (h : Misses F) (t : Nat) :
    ∀ B, ∃ a, t ≤ a ∧ ∀ b, a ≤ b → ∀ i, i ≤ B → ¬FitsCode i b F
  | 0 => (h 0 t).elim fun n hn => ⟨n,hn.1,fun _ le _ low ok =>
      hn.2 ((Nat.eq_zero_of_le_zero low) ▸ ok.2 n le _)⟩
  | B+1 => (h.cutoff t B).elim fun a ha => (h (B+1) a).elim fun n hn =>
      ⟨n,Nat.le_trans ha.1 hn.1,fun b le i low ok => (Nat.lt_or_eq_of_le low).elim
        (fun lt => ha.2 b (Nat.le_trans hn.1 le) i (Nat.le_of_lt_succ lt) ok)
        (fun eq => hn.2 (eq ▸ ok.2 n le _))⟩

theorem Misses.excludes (h : Misses F) (s : Frame) {q : Nat → Nat} (len : Poly q) (t : Nat) :
    ∃ a, t ≤ a ∧ ∀ b, a ≤ b → ¬NFit s q b F := by
  obtain ⟨B,represent⟩ := representative s len
  obtain ⟨a,le,cut⟩ := h.cutoff t B
  refine ⟨a,le,?_⟩
  intro b big fit
  obtain ⟨i,low,_,ok⟩ := represent b F fit
  exact cut b big i low ok

theorem Misses.excludes_d (h : Misses F) (s : Frame) (t : Nat) :
    ∃ a, t ≤ a ∧ ∀ b, a ≤ b → ¬DFit s b F :=
  (h.excludes s (Poly.constant 0) t).elim fun a ha =>
    ⟨a,ha.1,fun b big d => ha.2 b big (zero_iff.mpr d)⟩

def Lasting (F : Family) :=
  ∀ s : Frame, ∀ t, ∃ a, t ≤ a ∧ ∀ b, a ≤ b →
    NFit (linear (b+4)) (fun _ => 0) b F ∧ ¬DFit s b F

theorem lasting (h : Misses F) (all : Every F) : Lasting F :=
  fun s t => (h.excludes_d s t).elim fun a ha =>
    ⟨a,ha.1,fun b big => ⟨(all b).2,ha.2 b big⟩⟩

theorem arbitrary_late (h : Lasting F) (s : Frame) (t : Nat) :
    ∃ b, t ≤ b ∧ NFit (linear (b+4)) (fun _ => 0) b F ∧ ¬DFit s b F :=
  (h s t).elim fun a ha => ⟨a,ha.1,ha.2 a (Nat.le_refl _)⟩

theorem growing_cap :
    ∃ T : Nat → Bool, let F := language T
      ¬InNP F ∧ ¬InNP (Order.complement F) ∧ Every F ∧ Every (Order.complement F) ∧
      Lasting F ∧ Lasting (Order.complement F) :=
  let T := flipAt (reorder rows (zeroRule rows answers))
  have h : TwoSided T := stress_zero rows answers
  have both := h.misses
  ⟨T,both.1.outside,both.2.outside,(every T).1,(every T).2,
    lasting both.1 (every T).1,lasting both.2 (every T).2⟩

end PNP.Pure.Tape.Window.Loose

#print axioms PNP.Pure.Tape.Window.Loose.from_prefix
#print axioms PNP.Pure.Tape.Window.Loose.Realized.fit
#print axioms PNP.Pure.Tape.Window.Loose.Realized.compl
#print axioms PNP.Pure.Tape.Window.Loose.every
#print axioms PNP.Pure.Tape.Window.Loose.TwoSided.misses
#print axioms PNP.Pure.Tape.Window.Loose.Misses.not_eventually
#print axioms PNP.Pure.Tape.Window.Loose.Misses.outside
#print axioms PNP.Pure.Tape.Window.Loose.Misses.cutoff
#print axioms PNP.Pure.Tape.Window.Loose.Misses.excludes
#print axioms PNP.Pure.Tape.Window.Loose.Misses.excludes_d
#print axioms PNP.Pure.Tape.Window.Loose.lasting
#print axioms PNP.Pure.Tape.Window.Loose.arbitrary_late
#print axioms PNP.Pure.Tape.Window.Loose.growing_cap
