import PNP.PureSharpHigh

/-!
# Folding only the time and index axes

The last retained bit indicates overflow. The other low bits are
copied verbatim. Every value at or above the flag position names a
frozen time or an untouched cell in the application below.
-/

namespace PNP.Pure.Tape.TraceBound.Sharp

variable {n r k t j : Nat}

def timeAxis : Fin 6 := ⟨1,by decide⟩
def indexAxis : Fin 6 := ⟨2,by decide⟩

def foldBit (r k : Nat) (d : Fin 6) (j : Nat) (x : Input (Pin n)) :=
  if j = r then high r d k x else readBit d j x

def fold (r k : Nat) (x : Input (Pin n)) : Input (Pin r) :=
  fun p => if p.1 = timeAxis ∨ p.1 = indexAxis
    then foldBit r k p.1 p.2.val x else readBit p.1 p.2.val x

theorem fold_run (n k : Nat) (p : Program (Pin r)) :
    Run (raw n) (fun x => output p (fold r k x)) (p.size + (k+k)) := by
  have build := Run.list [timeAxis,indexAxis] (fun d => high r d k)
    (fun d _ => high_run n r d k) (t := p.size) (u := fun x => output p (fold r k x))
  change (∀ {V : Type} (e : Input (Pin n) → Input V), Keeps (raw n) e →
    (∀ d ∈ [timeAxis,indexAxis], Run e (high r d k) 0) →
    Run e (fun x => output p (fold r k x)) p.size) →
      Run (raw n) (fun x => output p (fold r k x)) (p.size + k*2) at build
  rw [Nat.mul_two] at build
  apply build
  intro V e keep saved
  apply Available.substitute
  intro i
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

theorem fold_axis (d : Fin 6) (x : Input (Pin n)) (width : r+k = n)
    (digits : ∀ j : Fin (n+1), x (d,j) = dig t j.val) (room : t ≤ top (n+1)) :
    ∃ v, v ≤ top (r+1) ∧ clip r v = clip r t ∧
      ∀ j : Fin (r+1), foldBit r k d j.val x = dig v j.val := by
  have le := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq width)
  if low : t ≤ top r then
    have bound := Nat.lt_of_lt_of_le (top_iff.mp low)
      (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) (Nat.le_succ r))
    refine ⟨t,top_iff.mpr bound,rfl,?_⟩
    intro i
    unfold foldBit
    if last : i.val = r then
      rw [ite_eq_left last,high_off d x width digits low,last]
      exact (beyond (top_iff.mp low) (Nat.le_refl r)).symm
    else
      rw [ite_eq_right last]
      have valid := Nat.le_trans (Nat.le_of_lt_succ i.isLt) le
      exact (bit_ok d x valid).trans (digits _)
  else
    let f := fun j => foldBit r k d j x
    let v := Binary.num (r+1) f
    have bound : v ≤ top (r+1) := top_iff.mpr (value_lt _)
    have set : dig v r = true := (Binary.num_dig f (Nat.lt_succ_self r)).trans
      ((ite_eq_left rfl).trans (high_on d x width digits room low))
    have large : ¬v ≤ top r := fun h =>
      Bool.false_ne_true ((beyond (top_iff.mp h) (Nat.le_refl r)).symm.trans set)
    exact ⟨v,bound,(clip_high large).trans (clip_high low).symm,
      fun j => (Binary.num_dig f j.isLt).symm⟩

theorem inactive {d : Fin 6} (off : ¬(d = timeAxis ∨ d = indexAxis))
    (tag t t' i i' a b w : Nat) :
    coord tag t i a b w d.val = coord tag t' i' a b w d.val := by
  match hd : d.val with
  | 0 => rfl
  | 1 => exact (off (.inl (Fin.ext hd))).elim
  | 2 => exact (off (.inr (Fin.ext hd))).elim
  | 3 | 4 | _+5 => rfl

theorem fold_address (width : r+k = n) (tag a b w : Nat) {i : Nat}
    (ht : t ≤ 2^n) (hi : i ≤ 2^n) :
    ∃ u v, u ≤ top (r+1) ∧ v ≤ top (r+1) ∧ clip r u = clip r t ∧ clip r v = clip r i ∧
      Same (fold r k (address n tag t i a b w)) (address r tag u v a b w) := by
  let x := address n tag t i a b w
  obtain ⟨u,hu,tu,times⟩ := fold_axis timeAxis x width (fun _ => rfl)
    (Nat.le_trans ht (endpoint_le _))
  obtain ⟨v,hv,iv,indices⟩ := fold_axis indexAxis x width (fun _ => rfl)
    (Nat.le_trans hi (endpoint_le _))
  refine ⟨u,v,hu,hv,tu,iv,?_⟩
  rintro ⟨d,j⟩
  unfold fold
  if active : d = timeAxis ∨ d = indexAxis then
    rw [ite_eq_left active]
    cases active with
    | inl eq =>
      subst d
      exact times _
    | inr eq =>
      subst d
      exact indices _
  else
    rw [ite_eq_right active]
    have le := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq width)
    have valid := Nat.le_trans (Nat.le_of_lt_succ j.isLt) le
    refine (bit_ok _ _ valid).trans ?_
    exact congrArg (fun u => dig u j.val) (inactive active tag t u i v a b w)

end PNP.Pure.Tape.TraceBound.Sharp

#print axioms PNP.Pure.Tape.TraceBound.Sharp.fold_run
#print axioms PNP.Pure.Tape.TraceBound.Sharp.fold_axis
#print axioms PNP.Pure.Tape.TraceBound.Sharp.inactive
#print axioms PNP.Pure.Tape.TraceBound.Sharp.fold_address
