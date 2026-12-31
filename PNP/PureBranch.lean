import PNP.PureBranchSwitch
import PNP.PureBranchTrim
import PNP.PureBranchInsert

/-!
# The tagged union at witness width n

A single verifier with the same width represents both branches. A
polynomial-time decision of the tagged union supplies a decision of
each member. Conversely the two members' deciders suffice for the union.
This permits finite conjunction of uniform decision claims without
selecting a difficult member by excluded middle.
-/

namespace PNP.Pure.Tape.Branch

open PNP.Pure.Tape.Window (AtWidth)

variable {n : Nat} {F G V W : Family}

theorem width_agrees (h : AtWidth F (fun n => n)) {x y : Word n} (same : Same x y) :
    F n x ↔ F n y := by
  obtain ⟨V,check,spec⟩ := h
  have swap : ∀ z : Word n, V (n+n) (append x z) ↔ V (n+n) (append y z) :=
    fun _ => agrees check (same_append same (fun _ => rfl))
  exact (spec n x).trans (Iff.trans
    ⟨fun w => w.elim fun z yes => ⟨z,(swap z).mp yes⟩,
     fun w => w.elim fun z yes => ⟨z,(swap z).mpr yes⟩⟩ (spec n y).symm)

theorem take_tail (b : Bool) (x : Word n) : Same (tail (prepend b x)) x :=
  fun i => (Lift.in_word (prepend b x) (Nat.succ_lt_succ i.isLt)).trans (Lift.in_word x i.isLt)

theorem restore (x : Word (n+1)) : Same (prepend (Lift.stream x 0) (tail x)) x := by
  intro i
  obtain ⟨i,lt⟩ := i
  cases i with
  | zero => exact Lift.in_word x lt
  | succ i =>
    have small := Nat.lt_of_succ_lt_succ lt
    exact (Lift.in_word (tail x) small).trans (Lift.in_word x lt)

theorem verify_p (hv : InP V) (hw : InP W) : InP (verify V W) :=
  Switch.pick_p (Edit.trimmed_p hv) (Edit.trimmed_p hw)

theorem together_width (hv : InP V) (hw : InP W) :
    AtWidth (together V W) (fun n => n) :=
  ⟨verify V W,verify_p hv hw,fun _ _ => Iff.rfl⟩

theorem pick_width (h : AtWidth F (fun n => n)) (g : AtWidth G (fun n => n)) :
    AtWidth (pick F G) (fun n => n) := by
  obtain ⟨V,hv,f⟩ := h
  obtain ⟨W,hw,j⟩ := g
  refine ⟨verify V W,verify_p hv hw,?_⟩
  intro n x
  change pick F G n x ↔ together V W n x
  cases n with
  | zero =>
    have eq : ∀ y : Word 0, V 0 (append (tail x) y) ↔ verify V W 0 (append x y) := by
      intro y
      change V 0 (tail x) ↔ V 0 (short (tail x))
      exact agrees hv fun i => False.elim (Nat.not_lt_zero _ i.isLt)
    change F 0 (tail x) ↔ _
    exact (f 0 (tail x)).trans
      ⟨fun w => w.elim fun y yes => ⟨y,(eq y).mp yes⟩,
       fun w => w.elim fun y yes => ⟨y,(eq y).mpr yes⟩⟩
  | succ n =>
    have choice : ∀ b : Bool, (if b then G else F) n (tail x) ↔
        ∃ y : Word n, (if b then W else V) (n+n) (append (tail x) y)
      | false => f n (tail x)
      | true => j n (tail x)
    exact (choice (Lift.stream x 0)).trans
      ((together_iff hv hw _ (tail x)).symm.trans
        (width_agrees (together_width hv hw) (restore x)))

theorem pick_iff (h : AtWidth F (fun n => n)) (g : AtWidth G (fun n => n)) :
    InP (pick F G) ↔ InP F ∧ InP G := by
  constructor
  · intro check
    refine ⟨transfer (Edit.prepend_p check false) ?_,transfer (Edit.prepend_p check true) ?_⟩
    · intro n x
      have head : Lift.stream (prepend false x) 0 = false := Lift.in_word _ (Nat.zero_lt_succ _)
      unfold pick
      rw [head]
      exact (width_agrees h (take_tail false x)).symm
    · intro n x
      have head : Lift.stream (prepend true x) 0 = true := Lift.in_word _ (Nat.zero_lt_succ _)
      unfold pick
      rw [head]
      exact (width_agrees g (take_tail true x)).symm
  · intro both
    exact Switch.pick_p both.1 both.2

theorem join_id {F G : Family} (h : AtWidth F (fun n => n)) (g : AtWidth G (fun n => n)) :
    ∃ H, AtWidth H (fun n => n) ∧ (InP H → InP F ∧ InP G) :=
  ⟨pick F G,pick_width h g,(pick_iff h g).mp⟩

theorem join {F G : Family} (h : AtWidth F (fun n => n)) (g : AtWidth G (fun n => n)) :
    ∃ H, InNP H ∧ (InP H → InP F ∧ InP G) :=
  ⟨pick F G,Window.at_width_np .variableN (pick_width h g),(pick_iff h g).mp⟩

/-- Each local implication may use a different language. The finite
construction does not require a function selecting all witnesses. -/
theorem pool {P : Nat → Prop} (b : Nat)
    (each : ∀ i, i ≤ b → ∃ F, AtWidth F (fun n => n) ∧ (InP F → P i)) :
    ∃ H, AtWidth H (fun n => n) ∧ (InP H → ∀ i, i ≤ b → P i) := by
  induction b with
  | zero =>
    obtain ⟨A,width,ok⟩ := each 0 (Nat.le_refl _)
    exact ⟨A,width,fun check _ low => (Nat.eq_zero_of_le_zero low).symm ▸ ok check⟩
  | succ b ih =>
    obtain ⟨A,prev,left⟩ := ih fun i low => each i (Nat.le_succ_of_le low)
    obtain ⟨B,last,right⟩ := each (b+1) (Nat.le_refl _)
    obtain ⟨H,width,both⟩ := join_id prev last
    refine ⟨H,width,?_⟩
    intro check i low
    exact (Nat.lt_or_eq_of_le low).elim
      (fun lt => left (both check).1 i (Nat.le_of_lt_succ lt))
      (fun eq => eq.symm ▸ right (both check).2)

theorem finite_witness {P : Nat → Prop} (b : Nat)
    (each : ∀ i, i ≤ b → ∃ F, AtWidth F (fun n => n) ∧ (InP F → P i))
    (no : ¬(∀ i, i ≤ b → P i)) : ∃ H, InNP H ∧ ¬InP H :=
  (pool b each).elim fun H h =>
    ⟨H,Window.at_width_np .variableN h.1,fun check => no (h.2 check)⟩

end PNP.Pure.Tape.Branch

#print axioms PNP.Pure.Tape.Branch.width_agrees
#print axioms PNP.Pure.Tape.Branch.take_tail
#print axioms PNP.Pure.Tape.Branch.restore
#print axioms PNP.Pure.Tape.Branch.verify_p
#print axioms PNP.Pure.Tape.Branch.together_width
#print axioms PNP.Pure.Tape.Branch.pick_width
#print axioms PNP.Pure.Tape.Branch.pick_iff
#print axioms PNP.Pure.Tape.Branch.join_id
#print axioms PNP.Pure.Tape.Branch.join
#print axioms PNP.Pure.Tape.Branch.pool
#print axioms PNP.Pure.Tape.Branch.finite_witness
