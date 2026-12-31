import PNP.PureSharpJointLower

/-!
# Exact joint cost of saturation

For r < n, computing all r+1 clipped digits of each selected axis
costs n gates per axis. The proof allows every intermediate gate to
be shared across outputs and across axes. If r = n no gate is needed.
-/

namespace PNP.Pure.Tape.TraceBound.Sharp

variable {X V I : Type} {want : I → Prop} {f : I → X → Bool} {e : X → Input V}
  {n r k c b : Nat} {axes : List (Fin 6)}

theorem Bundle.more (build : Bundle want f e c) (bound : c ≤ b) : Bundle want f e b := by
  cases build with
  | ready all => exact .ready all
  | save wire next cost => exact .save wire next (Nat.le_trans cost bound)

theorem Bundle.consume (build : Bundle want f e c) (all : ∀ i, want i) (p : Program I) :
    Run e (fun x => output p (fun i => f i x)) (p.size+c) := by
  induction build with
  | ready wires =>
    have h : Run _ _ p.size := Available.substitute p (fun i => wires i (all i))
    exact h.weaken (Nat.le_add_right _ _)
  | @save V e v a b c wire _ cost ih =>
    apply (Run.bind wire ih).weaken
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left cost _

theorem selected (l : List (Fin (r+1))) (p : Pin r)
    (h : p ∈ cross Prod.mk l axes) : p.1 ∈ axes := by
  induction axes with
  | nil => nomatch h
  | cons d tail ih =>
    cases Catalogue.split_mem h with
    | inl mem =>
      obtain ⟨j,_,eq⟩ := map_back _ _ mem
      subst p
      exact .head _
    | inr mem => exact .tail _ (ih mem)

theorem high_overflow (width : r+1+k = n) (d : Fin 6) (x : Input (Pin n)) :
    high (r+1) d k x = overflow r d x := by
  apply bool_agree
  constructor
  · intro bit
    obtain ⟨j,lo,hi,set⟩ := (high_iff _ _).mp bit
    have bound := Nat.le_trans hi (Nat.le_of_eq width)
    apply (any_iff _ _).mpr
    exact ⟨⟨j,Nat.lt_succ_of_le bound⟩,positions_all _ _,
      (ite_eq_left lo).trans ((bit_ok _ _ bound).symm.trans set)⟩
  · intro bit
    obtain ⟨j,_,set⟩ := (any_iff _ _).mp bit
    unfold highBit at set
    if lo : r < j.val then
      rw [ite_eq_left lo] at set
      have hi := Nat.le_of_lt_succ j.isLt
      exact (high_iff _ _).mpr ⟨j.val,lo,Nat.le_trans hi (Nat.le_of_eq width.symm),
        (bit_ok _ _ hi).trans set⟩
    else
      rw [ite_eq_right lo] at set
      exact (Bool.false_ne_true set).elim

theorem joint_upper (lt : r < n) (axes : List (Fin 6)) :
    Joint axes (Nat.le_of_lt lt) (axes.length*n) := by
  obtain ⟨k,width⟩ := Nat.le.dest lt
  let le := Nat.le_of_lt lt
  let f := fun p : Pin r => fun x : Input (Pin n) => shrink le x p
  let wanted := fun p : Pin r => p.1 ∈ axes
  have topBits := Bundle.list (want := wanted) (f := f) (e := raw n)
    (a := k) (b := axes.length*(r+1)) axes (overflow r)
    (fun d _ => (high_run n (r+1) d k).agree (high_overflow width d))
  have eq : axes.length*(r+1) + k*axes.length = axes.length*n := by
    rw [Nat.mul_comm k,← Nat.mul_add,width]
  rw [eq] at topBits
  apply topBits
  intro U env keep saved
  let l := cross Prod.mk (positions (r+1)) axes
  have each : ∀ i ∈ l, Run env (f i) 1 := by
    intro i mem
    let j : Fin (n+1) := ⟨i.2.val,Nat.lt_of_lt_of_le i.2.isLt (Nat.succ_le_succ le)⟩
    exact Run.gate .either (keep (Run.pin (k := 0) (raw n) (i.1,j))) (saved _ (selected _ _ mem))
  have all := Bundle.list (want := wanted) (f := f) l f each (b := 0)
    (fun _ _ avail => .ready (fun i yes => avail i (cross_has _ yes (positions_all _ i.2))))
  unfold l at all
  rw [Nat.zero_add,Nat.one_mul,cross_size,positions_length] at all
  exact all

theorem joint_exact (lt : r < n) (unique : axes.Nodup) :
    Joint axes (Nat.le_of_lt lt) c ↔ axes.length*n ≤ c :=
  ⟨joint_lower lt unique,fun room => Bundle.more (joint_upper lt axes) room⟩

theorem joint_identity (n : Nat) (axes : List (Fin 6)) : Joint axes (Nat.le_refl n) 0 := by
  apply Bundle.ready
  intro p _
  apply (Run.pin (k := 0) (raw n) p).agree
  intro x
  have off : overflow n p.1 x = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨j,_,bit⟩ := (any_iff _ _).mp yes
    exact Bool.false_ne_true ((ite_eq_right
      (Nat.not_lt_of_ge (Nat.le_of_lt_succ j.isLt))).symm.trans bit)
  unfold shrink
  rw [off]
  change x p = (x p || false)
  cases x p <;> rfl

theorem six_exact (lt : r < n) :
    Joint (positions 6) (Nat.le_of_lt lt) c ↔ 6*n ≤ c := by
  have result := joint_exact (c := c) lt (positions_unique 6)
  rw [positions_length] at result
  exact result

theorem shrink_tight (lt : r < n) (p : Program (Pin r)) :
    Run (raw n) (fun x => output p (shrink (Nat.le_of_lt lt) x)) (p.size+6*n) := by
  have all := (six_exact (c := 6*n) lt).mpr (Nat.le_refl _)
  exact Bundle.consume all (fun i => positions_all _ i.1) p

theorem two_exact (lt : r < n) :
    Joint [timeAxis,indexAxis] (Nat.le_of_lt lt) c ↔ n+n ≤ c := by
  have diff : timeAxis ≠ indexAxis :=
    fun e => (by decide : 1 ≠ 2) (congrArg Fin.val e)
  have unique : [timeAxis,indexAxis].Nodup := List.pairwise_cons.mpr
    ⟨fun _ h => (by cases h with | head => exact diff | tail _ m => nomatch m),
      List.pairwise_cons.mpr ⟨fun _ h => (nomatch h),.nil⟩⟩
  have result := joint_exact (c := c) lt unique
  change _ ↔ 2*n ≤ c at result
  rw [Nat.mul_comm 2,Nat.mul_two] at result
  exact result

def FoldWires (n r k c : Nat) :=
  Bundle (fun _ : Pin r => True) (fun p x => fold r k x p) (raw n) c

theorem flag_wires (width : r+k = n) : FoldWires n r k c ↔ k+k ≤ c := by
  constructor
  · intro build
    exact (exact_cost width).mp (fun p => Bundle.consume build (fun _ => trivial) p)
  · intro enough
    have build := Bundle.list (want := fun _ : Pin r => True) (f := fun p x => fold r k x p)
      (e := raw n) (a := k) (b := 0) [timeAxis,indexAxis] (fun d => high r d k)
      (fun d _ => high_run n r d k)
    apply Bundle.more _ (Nat.le_trans (Nat.le_of_eq (Nat.zero_add (k*2)))
      (Nat.le_trans (Nat.le_of_eq (Nat.mul_two k)) enough))
    apply build
    intro V env keep saved
    apply Bundle.ready
    intro i _
    if active : i.1 = timeAxis ∨ i.1 = indexAxis then
      if last : i.2.val = r then
        have mem : i.1 ∈ [timeAxis,indexAxis] := active.elim
          (fun eq => eq.symm ▸ List.Mem.head _)
          (fun eq => eq.symm ▸ List.Mem.tail _ (List.Mem.head _))
        exact (saved _ mem).agree fun _ =>
          (ite_eq_left last).symm.trans (ite_eq_left active).symm
      else
        exact (keep (bit_run n i.1 i.2.val)).agree fun _ =>
          (ite_eq_right last).symm.trans (ite_eq_left active).symm
    else
      exact (keep (bit_run n i.1 i.2.val)).agree fun _ => (ite_eq_right active).symm

end PNP.Pure.Tape.TraceBound.Sharp

#print axioms PNP.Pure.Tape.TraceBound.Sharp.Bundle.more
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Bundle.consume
#print axioms PNP.Pure.Tape.TraceBound.Sharp.selected
#print axioms PNP.Pure.Tape.TraceBound.Sharp.high_overflow
#print axioms PNP.Pure.Tape.TraceBound.Sharp.joint_upper
#print axioms PNP.Pure.Tape.TraceBound.Sharp.joint_exact
#print axioms PNP.Pure.Tape.TraceBound.Sharp.joint_identity
#print axioms PNP.Pure.Tape.TraceBound.Sharp.six_exact
#print axioms PNP.Pure.Tape.TraceBound.Sharp.shrink_tight
#print axioms PNP.Pure.Tape.TraceBound.Sharp.two_exact
#print axioms PNP.Pure.Tape.TraceBound.Sharp.flag_wires
