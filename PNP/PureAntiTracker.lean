import PNP.PureAntiEdition
import PNP.PureAntiFinite

/-!
# A bounded adversarial path for every small tape abstraction

The tracker may use the current control state, clipped head and mode.
It supplies allowed symbols for every column. Its update has to retain
unchanged possibilities and include the written symbol. It may forget
information. The directed graph stores no elapsed time.
-/

namespace PNP.Pure.Tape.TraceBound.Anti

set_option genInjectivity false

open PNP.Pure.Tape.Index

variable {Q Γ A : Type} {n L R t : Nat} {x : Word n} {M : Machine Q Γ}

structure Tracker (M : Machine Q Γ) (x : Word n) (L : Nat) (A : Type) where
  modes : List A
  all : ∀ v, v ∈ modes
  eq : DecidableEq A
  initial : A
  allows : A → Q → Nat → Nat → Γ → Prop
  known : ∀ v s h i a, Known (allows v s h i a)
  load : ∀ i, i ≤ L → allows initial M.start 0 i ((M.load x).cells i)
  update : A → Q → Nat → Γ → Nat → A
  carries : ∀ v s h a, h ≤ L → allows v s h h a →
    ∀ j, j ≤ L → Motion L h (direction (M.rule s a).move) j →
      let w := update v s h a j
      allows w (M.rule s a).next j h (M.rule s a).write ∧
      ∀ i, i ≤ L → (i ≠ h ∨ h = L) → ∀ b, allows v s h i b →
        allows w (M.rule s a).next j i b

abbrev Site (A Q : Type) (L : Nat) := A × Q × Fin (L+1)

variable (D : Tracker M x L A)

def rootNode : Site A Q L := (D.initial,M.start,⟨0,Nat.zero_lt_succ _⟩)

def nodes : List (Site A Q L) :=
  cross Prod.mk (cross Prod.mk (positions (L+1)) M.states) D.modes

theorem nodes_all (v : Site A Q L) : v ∈ nodes D :=
  cross_has Prod.mk (D.all v.1) (cross_has Prod.mk (M.allStates v.2.1) (positions_all _ _))

theorem nodes_length :
    (nodes D).length = D.modes.length * (M.states.length * (L+1)) := by
  unfold nodes
  rw [cross_size,cross_size,positions_length]

def Edge (v w : Site A Q L) :=
  ∃ a, D.allows v.1 v.2.1 v.2.2.val v.2.2.val a ∧
    Motion L v.2.2.val (direction (M.rule v.2.1 a).move) w.2.2.val ∧
    (M.rule v.2.1 a).next = w.2.1 ∧
    D.update v.1 v.2.1 v.2.2.val a w.2.2.val = w.1

def Breach (v : Site A Q L) :=
  ∃ a, D.allows v.1 v.2.1 v.2.2.val v.2.2.val a ∧
    M.accept v.2.1 = true ∧ (M.rule v.2.1 a).next = v.2.1 ∧
    (M.rule v.2.1 a).write = a ∧ direction (M.rule v.2.1 a).move = 1

theorem edge_known (v w : Site A Q L) : Known (Edge D v w) := by
  letI := D.eq
  letI := M.stateEq
  apply known_any M.symbols M.allSymbols
  intro a
  apply Known.and (D.known _ _ _ _ _)
  unfold Motion Universal.Moves
  exact known _

theorem breach_known (v : Site A Q L) : Known (Breach D v) := by
  letI := M.stateEq
  letI := M.symbolEq
  apply known_any M.symbols M.allSymbols
  intro a
  apply Known.and (D.known _ _ _ _ _)
  exact known _

def rank (v : A) := @Index.address A D.eq v (D.initial::D.modes)

theorem rank_start : rank D D.initial = 0 := ite_eq_left rfl

theorem rank_small (size : D.modes.length ≤ L) (v : A) : rank D v ≤ L :=
  Nat.le_trans (Nat.le_of_lt_succ (@Roster.address_lt A D.eq v (D.initial::D.modes)
    (.tail _ (D.all v)))) size

theorem rank_distinct (v w : A) (eq : rank D v = rank D w) : v = w :=
  @Roster.address_injective A D.eq v w (D.initial::D.modes)
    (.tail _ (D.all v)) (.tail _ (D.all w)) eq

theorem from_barrier (size : D.modes.length ≤ L)
    (safe : Barrier (Edge D) (rootNode D) (Breach D)) :
    Nonempty (Region M x L A) := by
  obtain ⟨S,base,good,step⟩ := safe
  let P (v : A) (q : Q) (h : Nat) := ∀ le : h ≤ L, S (v,q,⟨h,Nat.lt_succ_of_le le⟩)
  refine ⟨⟨rank D,rank_small D size,rank_distinct D,D.initial,rank_start D,
    P,D.allows,fun _ => base,D.load,?_,?_⟩⟩
  · intro v s h a le visit read accept same
    exact good _ (visit le) ⟨a,read,accept,congrArg Instruction.next same,
      congrArg Instruction.write same,congrArg direction (congrArg Instruction.move same)⟩
  · intro v s h a le visit read j hj motion
    refine ⟨D.update v s h a j,?_,D.carries v s h a le read j hj motion⟩
    intro bound
    exact step _ _ (visit le) ⟨a,read,motion,rfl,rfl⟩

theorem tracker_path (size : D.modes.length ≤ L) (no : ¬Nonempty (Region M x L A)) :
    Escape (Edge D) (rootNode D) (Breach D) (D.modes.length * (M.states.length * (L+1))) := by
  letI := D.eq
  letI := M.stateEq
  have split := reach_or_barrier (nodes D) (nodes_all D) (Edge D) (edge_known D)
    (rootNode D) (Breach D) (breach_known D)
  rw [nodes_length] at split
  exact split.elim id (fun ok => (no (from_barrier D size ok)).elim)

theorem local_path (legal : Legal M R) (read : Starts (code M R) x)
    (ok : DiagonalTime.CorrectAt M fixed x t)
    (S : Tracker M x (n+n) A) (size : S.modes.length ≤ n+n) :
    Escape (Edge S) (rootNode S) (Breach S)
      (S.modes.length * (M.states.length * (n+n+1))) :=
  tracker_path S size (no_region legal read ok)

end PNP.Pure.Tape.TraceBound.Anti

#print axioms PNP.Pure.Tape.TraceBound.Anti.nodes_all
#print axioms PNP.Pure.Tape.TraceBound.Anti.nodes_length
#print axioms PNP.Pure.Tape.TraceBound.Anti.edge_known
#print axioms PNP.Pure.Tape.TraceBound.Anti.breach_known
#print axioms PNP.Pure.Tape.TraceBound.Anti.rank_start
#print axioms PNP.Pure.Tape.TraceBound.Anti.rank_small
#print axioms PNP.Pure.Tape.TraceBound.Anti.rank_distinct
#print axioms PNP.Pure.Tape.TraceBound.Anti.from_barrier
#print axioms PNP.Pure.Tape.TraceBound.Anti.tracker_path
#print axioms PNP.Pure.Tape.TraceBound.Anti.local_path
