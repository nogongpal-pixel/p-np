import PNP.PureIndexBound
import PNP.PureUniform

/-!
# A finite challenge for a verifier and a decider

A frame fixes a bound on both table dimensions and one polynomial
clock. A local machine must actually halt on the whole input window.
Outside that window there is no correctness or termination premise.
-/

namespace PNP.Pure.Tape.Window

open PNP.Pure.Tape.Index

structure Frame where
  cap : Nat
  time : Nat → Nat
  bound : Poly time

variable {F G : Family} {Q Γ : Type} {q : Nat → Nat} {n b t : Nat} {r s : Frame}

def Within (M : Machine Q Γ) (r : Frame) :=
  M.states.length ≤ r.cap ∧ M.symbols.length ≤ r.cap

def Stops (M : Machine Q Γ) (r : Frame) (b : Nat) :=
  ∀ n, n ≤ b → ∀ x : Word n, M.halted (M.after x (r.time n)).state = true

def Decides (M : Machine Q Γ) (r : Frame) (b : Nat) (F : Family) :=
  ∀ n, n ≤ b → ∀ x : Word n, F n x ↔ M.result x (r.time n) = true

def Verifies (M : Machine Q Γ) (r : Frame) (q : Nat → Nat) (b : Nat) (F : Family) :=
  ∀ n, n ≤ b → ∀ x : Word n, F n x ↔
    ∃ y : Word (q n), M.result (append x y) (r.time (n+q n)) = true

def DFit (r : Frame) (b : Nat) (F : Family) :=
  ∃ (Q Γ : Type) (M : Machine Q Γ), Within M r ∧ Stops M r b ∧ Decides M r b F

def NFit (r : Frame) (q : Nat → Nat) (b : Nat) (F : Family) :=
  ∃ (Q Γ : Type) (M : Machine Q Γ),
    Within M r ∧ Stops M r (b+q b) ∧ Verifies M r q b F

def Agree (F G : Family) (b : Nat) :=
  ∀ n, n ≤ b → ∀ x : Word n, F n x ↔ G n x

def Below (r s : Frame) :=
  r.cap ≤ s.cap ∧ ∀ n, r.time n ≤ s.time n

def join (r s : Frame) : Frame :=
  ⟨r.cap + s.cap,_,r.bound.add s.bound⟩

theorem inc_left (r s : Frame) : Below r (join r s) :=
  ⟨Nat.le_add_right _ _,fun _ => Nat.le_add_right _ _⟩

theorem inc_right (r s : Frame) : Below s (join r s) :=
  ⟨Nat.le_add_left _ _,fun _ => Nat.le_add_left _ _⟩

theorem DFit.weaken (fit : DFit r b F) (le : Below r s) : DFit s b F := by
  obtain ⟨Q,Γ,M,size,stop,ok⟩ := fit
  have stable : ∀ n, n ≤ b → ∀ x : Word n,
      (M.after x (s.time n)).state = (M.after x (r.time n)).state :=
    fun n low x => M.stable x (stop n low x) (le.2 n)
  exact ⟨Q,Γ,M,⟨Nat.le_trans size.1 le.1,Nat.le_trans size.2 le.1⟩,
    fun n low x => (congrArg M.halted (stable n low x)).trans (stop n low x),
    fun n low x => (ok n low x).trans (bit_congr (congrArg M.accept (stable n low x)).symm)⟩

theorem DFit.transfer (fit : DFit r b G) (agree : Agree F G b) : DFit r b F := by
  obtain ⟨Q,Γ,M,size,stop,ok⟩ := fit
  exact ⟨Q,Γ,M,size,stop,fun n low x => (agree n low x).trans (ok n low x)⟩

theorem DFit.restrict (fit : DFit r b F) (le : t ≤ b) : DFit r t F := by
  obtain ⟨Q,Γ,M,size,stop,ok⟩ := fit
  exact ⟨Q,Γ,M,size,fun n low => stop n (Nat.le_trans low le),
    fun n low => ok n (Nat.le_trans low le)⟩

theorem global_d (h : InP F) : ∃ r, ∀ b, DFit r b F := by
  obtain ⟨Q,Γ,M,time,poly,works⟩ := h
  exact ⟨⟨M.states.length+M.symbols.length,time,poly⟩,fun _ =>
    ⟨Q,Γ,M,⟨Nat.le_add_right _ _,Nat.le_add_left _ _⟩,
     fun n _ x => (works n x).1,fun n _ x => (works n x).2⟩⟩

theorem global_n (h : InNP F) : ∃ r q, Poly q ∧ ∀ b, NFit r q b F := by
  obtain ⟨V,q,verifier,len,spec⟩ := h
  obtain ⟨Q,Γ,M,time,poly,works⟩ := verifier
  refine ⟨⟨M.states.length+M.symbols.length,time,poly⟩,q,len,fun _ =>
    ⟨Q,Γ,M,⟨Nat.le_add_right _ _,Nat.le_add_left _ _⟩,
     fun n _ x => (works n x).1,?_⟩⟩
  intro n _ x
  exact (spec n x).trans
    ⟨fun yes => yes.elim fun y ok => ⟨y,(works _ _).2.mp ok⟩,
     fun yes => yes.elim fun y ok => ⟨y,(works _ _).2.mpr ok⟩⟩

theorem zero_iff : NFit r (fun _ => 0) b F ↔ DFit r b F := by
  constructor
  · intro fit
    obtain ⟨Q,Γ,M,size,stop,ok⟩ := fit
    exact ⟨Q,Γ,M,size,stop,fun n low x => (ok n low x).trans
      ⟨fun yes => yes.elim fun _ hy => hy,fun h => ⟨fun _ => false,h⟩⟩⟩
  · intro fit
    obtain ⟨Q,Γ,M,size,stop,ok⟩ := fit
    exact ⟨Q,Γ,M,size,stop,fun n low x => (ok n low x).trans
      ⟨fun h => ⟨fun _ => false,h⟩,fun yes => yes.elim fun _ hy => hy⟩⟩

theorem NFit.restrict (fit : NFit r q b F) (len : Poly q) (le : t ≤ b) : NFit r q t F := by
  obtain ⟨Q,Γ,M,size,stop,ok⟩ := fit
  have cap := Nat.add_le_add le (lengths_increase len le)
  exact ⟨Q,Γ,M,size,fun n low => stop n (Nat.le_trans low cap),
    fun n low => ok n (Nat.le_trans low le)⟩

end PNP.Pure.Tape.Window

#print axioms PNP.Pure.Tape.Window.inc_left
#print axioms PNP.Pure.Tape.Window.inc_right
#print axioms PNP.Pure.Tape.Window.DFit.weaken
#print axioms PNP.Pure.Tape.Window.DFit.transfer
#print axioms PNP.Pure.Tape.Window.DFit.restrict
#print axioms PNP.Pure.Tape.Window.global_d
#print axioms PNP.Pure.Tape.Window.global_n
#print axioms PNP.Pure.Tape.Window.zero_iff
#print axioms PNP.Pure.Tape.Window.NFit.restrict
