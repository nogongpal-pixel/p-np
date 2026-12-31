import PNP.PureSharpAddress

/-!
# Exact overhead on the legal head requests alone

The adapter may choose *any* representative for each saturated
coordinate, independently at every request and separately for every
consumer. It need only handle the legal head addresses. A consumer
testing whether one coordinate is nonzero already forces the full
overhead whenever the clipping threshold is positive.
-/

namespace PNP.Pure.Tape.TraceBound.Sharp

variable {n r k c t i : Nat}

def LegalFold (n r c : Nat) :=
  ∀ p : Program (Pin r), ∃ q : Program (Pin n), q.size ≤ p.size+c ∧
    ∀ t i, t ≤ 2^n → i ≤ 2^n →
      ∃ u v, u ≤ top (r+1) ∧ v ≤ top (r+1) ∧ clip r u = clip r t ∧ clip r v = clip r i ∧
        decode q 2 t i 0 0 0 = decode p 2 u v 0 0 0

theorem clip_zero (pos : 0 < r) : clip r i = 0 ↔ i = 0 := by
  if low : i ≤ top r then
    rw [clip_low low]
  else
    rw [clip_high low]
    have one : 1 ≤ top r :=
      top_iff.mpr (Nat.pow_le_pow_right (i := 1) (by decide : 0 < 2) pos)
    exact ⟨fun e => (Nat.ne_of_lt one e.symm).elim,
      fun eq => (low (eq.symm ▸ Nat.zero_le _)).elim⟩

theorem full_flag (d : Fin 6) (x : Input (Pin r))
    (read : ∀ j : Fin (r+1), x (d,j) = dig t j.val)
    (bound : t ≤ top (r+1)) : high 0 d r x = true ↔ t ≠ 0 := by
  have len := Nat.zero_add r
  constructor
  · intro h eq
    have low : t ≤ top 0 := eq.symm ▸ Nat.zero_le _
    exact Bool.false_ne_true ((high_off d x len read low).symm.trans h)
  · intro ne
    exact high_on d x len read bound fun low => ne (Nat.eq_zero_of_le_zero low)

theorem origin_detector (r : Nat) :
    ∃ p : Program (Pin r), p.size ≤ r+r+1 ∧
      ∀ t i, t ≤ top (r+1) → i ≤ top (r+1) →
        (decode p 2 t i 0 0 0 = true ↔ t ≠ 0 ∨ i ≠ 0) := by
  obtain ⟨p,len,ok⟩ := Run.gate .either
    (high_run r 0 timeAxis r) (high_run r 0 indexAxis r)
  refine ⟨p,len,?_⟩
  intro t i ht hi
  let a := request r 2 t i
  have left := full_flag timeAxis a (fun _ => rfl) ht
  have right := full_flag indexAxis a (fun _ => rfl) hi
  have bit : decode p 2 t i 0 0 0 = (high 0 timeAxis r a || high 0 indexAxis r a) := ok a
  rw [bit]
  refine (or_bit _ _).symm.trans ?_
  exact ⟨fun h => h.elim (fun x => .inl (left.mp x)) (fun x => .inr (right.mp x)),
    fun h => h.elim (fun x => .inl (left.mpr x)) (fun x => .inr (right.mpr x))⟩

theorem origin_required {q : Program (Pin n)}
    (test : ∀ t i, t ≤ 2^n → i ≤ 2^n → (decode q 2 t i 0 0 0 = true ↔ t ≠ 0 ∨ i ≠ 0)) :
    n+n+1 ≤ q.size := by
  obtain ⟨l,count,keep⟩ := Hostile.pin_bound q
  have no : decode q 2 0 0 0 0 0 ≠ true := fun e =>
    ((test 0 0 (Nat.zero_le _) (Nat.zero_le _)).mp e).elim (fun h => h rfl) (fun h => h rfl)
  have flip : ∀ j : Fin (n+1), ∀ b, b ≠ j.val → dig 0 b = dig (2^j.val) b :=
    fun _ b ne => (dig_zero _).trans (Origin.off_power _ _ (Ne.symm ne)).symm
  have bound := fun j : Fin (n+1) => Nat.pow_le_pow_right (Nat.zero_lt_succ 1)
    (Nat.le_of_lt_succ j.isLt)
  have ne := fun j : Fin (n+1) => Nat.ne_of_gt (Nat.two_pow_pos j.val)
  have pins : n+1+(n+1) ≤ l.length := two_lists _ _ (all_axis timeAxis) (all_axis indexAxis)
    (fun _ _ e => (by decide : 1 ≠ 2) (congrArg (fun a => a.1.val) e))
    (fun j => mandatory keep (time_only (k := j) 2 0 (flip j)) (fun eq =>
      no (eq.trans ((test _ _ (bound j) (Nat.zero_le _)).mpr (.inl (ne j))))))
    (fun j => mandatory keep (column_only (k := j) 2 0 (flip j)) (fun eq =>
      no (eq.trans ((test _ _ (Nat.zero_le _) (bound j)).mpr (.inr (ne j))))))
  rw [Nat.succ_add] at pins
  exact Nat.le_of_succ_le_succ (Nat.le_trans pins count)

theorem legal_exact (pos : 0 < r) (width : r+k = n) :
    LegalFold n r c ↔ k+k ≤ c := by
  constructor
  · intro all
    obtain ⟨p,len,test⟩ := origin_detector r
    obtain ⟨q,cost,ok⟩ := all p
    have low : n+n+1 ≤ q.size := by
      apply origin_required
      intro t i ht hi
      obtain ⟨u,v,hu,hv,ut,vi,same⟩ := ok t i ht hi
      rw [same]
      refine (test u v hu hv).trans ?_
      have one : u = 0 ↔ t = 0 :=
        (clip_zero pos).symm.trans ((iff_of_eq (congrArg (fun a => a = 0) ut)).trans (clip_zero pos))
      have two : v = 0 ↔ i = 0 :=
        (clip_zero pos).symm.trans ((iff_of_eq (congrArg (fun a => a = 0) vi)).trans (clip_zero pos))
      exact ⟨fun h => h.elim (fun z => .inl (fun e => z (one.mpr e)))
          (fun z => .inr (fun e => z (two.mpr e))),
        fun h => h.elim (fun z => .inl (fun e => z (one.mp e)))
          (fun z => .inr (fun e => z (two.mp e)))⟩
    have bound := Nat.le_trans low (Nat.le_trans cost (Nat.add_le_add_right len _))
    rw [← width,Nat.add_add_add_comm r k r k,Nat.succ_add] at bound
    have same := Nat.le_of_succ_le_succ bound
    exact Nat.le_of_not_lt fun lt => Nat.not_le_of_lt (Nat.add_lt_add_left lt _) same
  · intro enough p
    obtain ⟨q,cost,ok⟩ := fold_run n k p
    refine ⟨q,Nat.le_trans cost (Nat.add_le_add_left enough _),?_⟩
    intro t i ht hi
    obtain ⟨u,v,hu,hv,ut,vi,same⟩ := fold_address width 2 0 0 0 ht hi
    exact ⟨u,v,hu,hv,ut,vi,(ok _).trans (program_respects p same)⟩

theorem legal_zero (n c : Nat) : LegalFold n 0 c := by
  intro p
  let b := decode p 2 0 0 0 0 0
  have zero : ∀ t, clip 0 t = 0 := by
    intro t
    if low : t ≤ top 0 then
      exact (clip_low low).trans (Nat.eq_zero_of_le_zero low)
    else exact clip_high low
  exact ⟨.const b (.output none),Nat.zero_le _, fun t i _ _ =>
    ⟨0,0,Nat.zero_le _,Nat.zero_le _,(zero _).trans (zero t).symm,
      (zero _).trans (zero i).symm,rfl⟩⟩

end PNP.Pure.Tape.TraceBound.Sharp

#print axioms PNP.Pure.Tape.TraceBound.Sharp.clip_zero
#print axioms PNP.Pure.Tape.TraceBound.Sharp.full_flag
#print axioms PNP.Pure.Tape.TraceBound.Sharp.origin_detector
#print axioms PNP.Pure.Tape.TraceBound.Sharp.origin_required
#print axioms PNP.Pure.Tape.TraceBound.Sharp.legal_exact
#print axioms PNP.Pure.Tape.TraceBound.Sharp.legal_zero
