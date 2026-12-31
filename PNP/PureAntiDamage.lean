import PNP.PureAntiMemory
import PNP.PureTracePair

/-!
# An accepting stationary scan after adversarial reads

A damaged path is not a run of the original machine. It must remember
the last symbol at every protected cell. At all other positions the
environment may supply an arbitrary letter at each read. Positions at
or beyond the tail are summarized by L and move according to Motion.
-/

namespace PNP.Pure.Tape.TraceBound.Anti

set_option genInjectivity false

open PNP.Pure.Tape.Index

variable {Q Γ A : Type} {n L k R t : Nat} {x : Word n} {M : Machine Q Γ} {J : List Nat}

inductive Damage (M : Machine Q Γ) (c : Config Q Γ) (L : Nat) (J : List Nat) :
    Nat → Q → Nat → (Nat → Γ) → Prop where
  | begin : Damage M c L J 0 c.state c.head c.cells
  | step {u : Nat} {s : Q} {h : Nat} {f : Nat → Γ}
      (before : Damage M c L J u s h f) (a : Γ) (read : h ∈ J → a = f h)
      (j : Nat) (hj : j ≤ L) (go : Motion L h (direction (M.rule s a).move) j) :
      Damage M c L J (u+1) (M.rule s a).next j (markedWrite f h (M.rule s a).write)

def AnomalyAt (M : Machine Q Γ) (c : Config Q Γ) (L : Nat) (J : List Nat) :=
  ∃ k, k ≤ M.symbols.length ^ J.length * (M.states.length * (L+1)) ∧
    ∃ s h f, Damage M c L J k s h f ∧
      ∃ a, (h ∈ J → a = f h) ∧ M.accept s = true ∧
        M.rule s a = ⟨s,a,.stay⟩

abbrev Anomaly (M : Machine Q Γ) (x : Word n) := AnomalyAt M (M.load x)

variable (W : Cache M J A) (unseen : L ∉ J)

def entry (c : Config Q Γ) (hc : c.head ≤ L) : Site A Q L :=
  (W.encode c.cells,c.state,⟨c.head,Nat.lt_succ_of_le hc⟩)

variable {c : Config Q Γ} {hc : c.head ≤ L}

theorem damaged_trail {v : Site A Q L}
    (path : Trail (Edge (track W x unseen)) (entry W c hc) k v) :
    ∃ f, Damage M c L J k v.2.1 v.2.2.val f ∧
      ∀ i, i ∈ J → W.read v.1 i = f i := by
  induction path with
  | start => exact ⟨_,.begin,W.law _⟩
  | @more t v w _ step ih =>
    obtain ⟨f,prev,info⟩ := ih
    obtain ⟨a,read,go,state,slot⟩ := step
    have real : v.2.2.val ∈ J → a = f v.2.2.val :=
      fun mem => (read mem).trans (info _ mem)
    have after := Damage.step prev a real w.2.2.val (Nat.le_of_lt_succ w.2.2.isLt) go
    rw [state] at after
    refine ⟨_,after,?_⟩
    intro i mem
    rw [←slot]
    change W.read (W.encode (markedWrite (W.read v.1) v.2.2.val
      (M.rule v.2.1 a).write)) i = _
    rw [W.law _ _ mem]
    unfold markedWrite
    rw [info i mem]

theorem instruction_eq {r : Instruction Q Γ} {s : Q} {a : Γ}
    (state : r.next = s) (write : r.write = a) (move : direction r.move = 1) :
    r = ⟨s,a,.stay⟩ := by
  cases r with
  | mk u b m =>
    change u = s at state
    change b = a at write
    have stay : m = .stay := fixed_move move
    subst u b m
    rfl

theorem from_escape
    (bad : Escape (Edge (track W x unseen)) (entry W c hc)
      (Breach (track W x unseen)) (W.entries.length * (M.states.length * (L+1)))) :
    AnomalyAt M c L J := by
  obtain ⟨k,le,v,walk,a,read,yes,state,write,move⟩ := bad
  obtain ⟨f,path,mem⟩ := damaged_trail W unseen walk
  rw [W.count] at le
  exact ⟨k,le,_,_,f,path,a,fun keep => (read keep).trans (mem _ keep),yes,
    instruction_eq state write move⟩

theorem anomaly_of_lower (sz : Universal.TableauProof.Fits M L R n)
    (lower : ¬Brief M x R L) (unprotected : L ∉ J)
    (bound : M.symbols.length ^ J.length ≤ L) :
    Anomaly M x L J := by
  obtain ⟨A,⟨D⟩⟩ := cache_exists M J
  have small := Nat.le_trans (Nat.le_of_eq D.count) bound
  exact from_escape D unprotected (x := x) (c := M.load x) (hc := Nat.zero_le _)
    (tracker_path (track D x unprotected) small (excludes_region sz lower))

theorem protected_path (legal : Legal M R) (read : Starts (code M R) x)
    (ok : DiagonalTime.CorrectAt M fixed x t)
    (unprotected : n+n ∉ J) (bound : M.symbols.length ^ J.length ≤ n+n) :
    Anomaly M x (n+n) J :=
  anomaly_of_lower (fixed_size legal read) (fixed_lower M legal read ok).2 unprotected bound

end PNP.Pure.Tape.TraceBound.Anti

#print axioms PNP.Pure.Tape.TraceBound.Anti.damaged_trail
#print axioms PNP.Pure.Tape.TraceBound.Anti.instruction_eq
#print axioms PNP.Pure.Tape.TraceBound.Anti.from_escape
#print axioms PNP.Pure.Tape.TraceBound.Anti.anomaly_of_lower
#print axioms PNP.Pure.Tape.TraceBound.Anti.protected_path
