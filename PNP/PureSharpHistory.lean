import PNP.PureSharpExample

/-!
# The sweep at every time and cell

The head and state depend only on the time and length. Cells strictly
to the left of the head have already been erased. At most one cell
carries a marker, and every unread cell keeps its original symbol.
-/

namespace PNP.Pure.Tape.TraceBound.Sharp.Scan

open Universal Universal.TableauProof

variable {m i t : Nat}

def half (t : Nat) := (readDigit 1 t).1

def status (m t : Nat) :=
  if t = 0 then first else if m*2 < t then success else if dig t 0 then probe else seek

def position (m t : Nat) := if m < half t then m else half t

def sample (m t j : Nat) (v : Origin.Pair) :=
  if j < m then
    if j < half t then empty else
    if j = half t ∧ dig t 0 = true then marker else v
  else empty

theorem half_push (i : Nat) (b : Bool) : half (push i b) = i :=
  congrArg Prod.fst (read_push _ _)

theorem erased (y : Word m) (inside : i ≤ m) :
    ∀ j, j < i → (machine.after y (i*2)).cells j = empty := by
  induction i with
  | zero => exact fun j low => (Nat.not_lt_zero j low).elim
  | succ i ih =>
    have mark := probing y inside
    intro j low
    rw [Nat.succ_mul]
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ low) with
    | inr eq =>
      subst j
      let c := machine.after y (i*2+1)
      have run : Goes c seek empty .right := by
        unfold Goes
        change rule (machine.after y (i*2+1)).state
          ((machine.after y (i*2+1)).cells (machine.after y (i*2+1)).head) = _
        rw [mark.1,mark.2.1,mark.2.2.1]
        rfl
      exact (congrArg (machine.step c).cells mark.2.1.symm).trans (next run).2.2
    | inl before =>
      have head : (machine.after y (i*2)).head = i := by
        cases i with
        | zero => rfl
        | succ i => exact (seeking y (Nat.zero_lt_succ _) (Nat.le_of_succ_le inside)).2.1
      exact (untouched machine (machine.after y (i*2+1))
        (fun eq => Nat.ne_of_lt before (eq.trans mark.2.1))).trans
        ((untouched machine (machine.after y (i*2))
          (fun eq => Nat.ne_of_lt before (eq.trans head))).trans
          (ih (Nat.le_of_succ_le inside) _ before))

theorem unloaded (y : Word m) (j : Nat) (out : ¬j < m) :
    (machine.load y).cells j = empty := dite_eq_right out

theorem cells_even (y : Word m) (inside : i ≤ m) (j : Nat) :
    (machine.after y (i*2)).cells j =
      sample m (i*2) j ((machine.load y).cells j) := by
  change _ = sample m (push i false) j _
  unfold sample
  rw [half_push,dig_push_zero]
  if low : j < i then
    rw [ite_eq_left (Nat.lt_of_lt_of_le low inside),ite_eq_left low]
    exact erased y inside j low
  else
    have tail : (machine.after y (i*2)).cells j = (machine.load y).cells j := by
      cases i with
      | zero => rfl
      | succ i => exact (seeking y (Nat.zero_lt_succ _) inside).2.2.2 j (Nat.le_of_not_lt low)
    rw [tail]
    if mem : j < m then
      rw [ite_eq_left mem,ite_eq_right low,ite_eq_right (fun h => Bool.false_ne_true h.2)]
    else
      rw [ite_eq_right mem]
      exact unloaded y j mem

theorem cells_odd (y : Word m) (inside : i < m) (j : Nat) :
    (machine.after y (i*2+1)).cells j =
      sample m (i*2+1) j ((machine.load y).cells j) := by
  have mark := probing y inside
  change _ = sample m (push i true) j _
  unfold sample
  rw [half_push,dig_push_zero]
  cases Nat.lt_or_ge j i with
  | inl low =>
    have head : (machine.after y (i*2)).head = i := by
      cases i with
      | zero => rfl
      | succ i => exact (seeking y (Nat.zero_lt_succ _) (Nat.le_of_lt inside)).2.1
    rw [ite_eq_left (Nat.lt_trans low inside),ite_eq_left low]
    exact (untouched machine (machine.after y (i*2))
      (fun eq => Nat.ne_of_lt low (eq.trans head))).trans (erased y (Nat.le_of_lt inside) _ low)
  | inr right =>
    cases Nat.lt_or_eq_of_le right with
    | inr eq =>
      subst j
      rw [ite_eq_left inside,ite_eq_right (Nat.lt_irrefl _),ite_eq_left ⟨rfl,rfl⟩]
      exact mark.2.2.1
    | inl later =>
      rw [mark.2.2.2.2 _ later]
      if mem : j < m then
        rw [ite_eq_left mem,ite_eq_right (Nat.not_lt_of_ge right),
          ite_eq_right (fun h => Nat.ne_of_lt later h.1.symm)]
      else
        rw [ite_eq_right mem]
        exact unloaded y j mem

theorem end_blank (y : Word m) (pos : 0 < m) (j : Nat) :
    (machine.after y (m*2+1)).cells j = empty := by
  if atEnd : j = m then
    subst j
    exact (complete y pos).2.2
  else
    have ready := seeking y pos (Nat.le_refl _)
    have old := untouched machine (machine.after y (m*2)) (fun eq => atEnd (eq.trans ready.2.1))
    cases Nat.lt_or_ge j m with
    | inl low => exact old.trans (erased y (Nat.le_refl _) j low)
    | inr high =>
      exact old.trans ((ready.2.2.2 j high).trans (unloaded y j (Nat.not_lt_of_ge high)))

def History (y : Word m) (t : Nat) :=
  let c := machine.after y t
  c.state = status m t ∧ c.head = position m t ∧
    ∀ j, c.cells j = sample m t j ((machine.load y).cells j)

theorem history_early (y : Word m) (early : t ≤ m*2) : History y t := by
  obtain ⟨i,b,rfl⟩ := split_digit t
  have within : i ≤ m := Nat.le_of_mul_le_mul_right
    (Nat.le_trans (Nat.le_add_right _ _) early) (Nat.zero_lt_succ 1)
  have atPos : position m (push i b) = i := by
    unfold position
    rw [half_push,ite_eq_right (Nat.not_lt_of_ge within)]
  unfold History
  dsimp only
  rw [atPos]
  cases b with
  | false =>
    refine ⟨?_,?_,cells_even y within⟩
    · cases i with
      | zero => rfl
      | succ i =>
        have ne : push (i+1) false ≠ 0 := Nat.ne_of_gt
          (Nat.mul_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))
        unfold status
        rw [ite_eq_right ne,ite_eq_right (Nat.not_lt_of_ge early),dig_push_zero]
        exact (seeking y (Nat.zero_lt_succ _) within).1
    · cases i with
      | zero => rfl
      | succ i => exact (seeking y (Nat.zero_lt_succ _) within).2.1
  | true =>
    have less : i < m := Nat.lt_of_not_ge fun ge =>
      Nat.not_le_of_lt early (Nat.mul_le_mul_right 2 ge)
    have mark := probing y less
    refine ⟨?_,mark.2.1,cells_odd y less⟩
    unfold status
    rw [ite_eq_right (show push i true ≠ 0 from Nat.ne_of_gt (Nat.zero_lt_succ _)),
      ite_eq_right (Nat.not_lt_of_ge early),dig_push_zero]
    exact mark.1

theorem history (y : Word m) (pos : 0 < m) (t : Nat) : History y t := by
  if early : t ≤ m*2 then exact history_early y early else
    have late := Nat.lt_of_not_ge early
    have over : m ≤ half t := by
      obtain ⟨i,b,rfl⟩ := split_digit t
      rw [half_push]
      exact Nat.le_of_not_lt fun lt => Nat.not_lt_of_ge (Nat.le_of_lt late) (push_lt lt b)
    have done := complete y pos
    have halt : machine.halted (machine.after y (m*2+1)).state = true :=
      congrArg machine.halted done.1
    have frozen := after_stop halt late
    have live := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) late)
    refine ⟨?_,?_,?_⟩
    · unfold status
      rw [ite_eq_right live,ite_eq_left late]
      exact frozen.1.trans done.1
    · unfold position
      cases Nat.lt_or_eq_of_le over with
      | inl lt =>
        rw [ite_eq_left lt]
        exact frozen.2.1.trans done.2.1
      | inr eq =>
        rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_eq eq.symm))]
        exact (frozen.2.1.trans done.2.1).trans eq
    · intro j
      rw [frozen.2.2 j,end_blank y pos]
      unfold sample
      if low : j < m then
        rw [ite_eq_left low,ite_eq_left (Nat.lt_of_lt_of_le low over)]
      else rw [ite_eq_right low]

end PNP.Pure.Tape.TraceBound.Sharp.Scan

#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.half_push
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.erased
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.unloaded
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.cells_even
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.cells_odd
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.end_blank
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.history_early
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.history
