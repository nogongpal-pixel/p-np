import PNP.PureAntiMask

/-!
# A spurious read outside a protected column

Before a damaged run first departs from the true computation, an
unprotected visit to a nonhalting state would already suffice to trigger
the new letter. One additional step fits the extended machine's budget.
-/

namespace PNP.Pure.Tape.TraceBound.Anti.Mask

open Universal.TableauProof

variable {Q Γ : Type} {M : Machine Q Γ} {n u L k h : Nat}
  {J : List Nat} {x : Word n} {s : Q} {f : Nat → Γ}
  {c : Config Q Γ} {v : Lifted Q Γ}

theorem count_states (M : Machine Q Γ) : (machine M).states.length = M.states.length+1 :=
  congrArg Nat.succ (mapped_length some M.states)

theorem count_symbols (M : Machine Q Γ) : (machine M).symbols.length = M.symbols.length+1 :=
  congrArg Nat.succ (mapped_length some M.symbols)

def bound (M : Machine Q Γ) (L : Nat) (J : List Nat) :=
  M.symbols.length ^ J.length * (M.states.length * (L+1))

theorem extra (M : Machine Q Γ) (L : Nat) (J : List Nat) :
    bound M L J < bound (machine M) L J := by
  unfold bound
  rw [count_states,count_symbols]
  exact Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _))
    (Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.zero_lt_succ _))
      (Nat.pow_pos (Nat.zero_lt_succ _)))

theorem vertex_bound (path : Damage M c L J k s h f) (low : c.head ≤ L) : h ≤ L := by
  cases path with
  | begin => exact low
  | step _ _ _ _ hj _ => exact hj

theorem translate (cp : Copy c v) (path : Damage M c L J k s h f) :
    ∃ g, Damage (machine M) v L J k (some s) h g ∧ ∀ i, g i = some (f i) := by
  induction path with
  | begin =>
    refine ⟨v.cells,?_,cp.2.2⟩
    rw [←cp.1,←cp.2.1]
    exact .begin
  | @step t s h f before a read j hj go ih =>
    obtain ⟨g,walk,letters⟩ := ih
    have same : h ∈ J → some a = g h :=
      fun mem => (congrArg some (read mem)).trans (letters h).symm
    have step := Damage.step walk (some a) same j hj go
    refine ⟨_,step,?_⟩
    intro i
    unfold markedWrite
    if eq : i = h then
      rw [ite_eq_left eq,ite_eq_left eq]
      rfl
    else
      rw [ite_eq_right eq,ite_eq_right eq]
      exact letters i

theorem must_read (cp : Copy c v) (low : c.head ≤ L) (safe : ¬AnomalyAt (machine M) v L J)
    (path : Damage M c L J k s h f) (early : k ≤ bound M L J)
    (live : M.halted s ≠ true) : h ∈ J := by
  rcases Arity.either_mem h J with hit | miss
  · exact hit
  obtain ⟨g,walk,_⟩ := translate cp path
  have fake : h ∈ J → (none : Option Γ) = g h := fun mem => (miss mem).elim
  have ruleEq : (machine M).rule (some s) none = ⟨none,none,.stay⟩ := ite_eq_right live
  have motion : Motion L h (Index.direction ((machine M).rule (some s) none).move) h := by
    rw [ruleEq]
    exact .inl ((move_iff .stay).mpr rfl)
  have next := Damage.step walk none fake h (vertex_bound path low) motion
  rw [ruleEq] at next
  exact (safe ⟨k+1,Nat.lt_of_le_of_lt early (extra M L J),none,h,_,next,
    none,fun mem => (miss mem).elim,rfl,rfl⟩).elim

def Faithful (M : Machine Q Γ) (x : Word n) (t : Nat) (s : Q) (h : Nat) (f : Nat → Γ) :=
  (M.after x t).state = s ∧ (M.after x t).head = h ∧ ∀ i, (M.after x t).cells i = f i

theorem accurate {t j : Nat} {a : Γ} (real : Faithful M x t s h f)
    (read : a = f h) (go : Motion L h (Index.direction (M.rule s a).move) j) (low : h ≠ L) :
    Faithful M x (t+1) (M.rule s a).next j (markedWrite f h (M.rule s a).write) := by
  let c := M.after x t
  have symbol := (real.2.2 h).trans read.symm
  have seen := read_rule M real.1 real.2.1 symbol
  have pos : j = advance h (M.rule s a).move :=
    go.elim (fun step => (move_iff _).mp step) (fun far => (low far.1).elim)
  refine ⟨seen.1,seen.2.trans pos.symm,?_⟩
  intro i
  unfold markedWrite
  if eq : i = h then
    subst i
    rw [ite_eq_left rfl]
    have key := congr (congrArg M.rule real.1) ((congrArg c.cells real.2.1).trans symbol)
    exact (congrArg (M.step c).cells real.2.1.symm).trans
      ((changed M c).trans (congrArg Instruction.write key))
  else
    rw [ite_eq_right eq]
    exact (untouched M c (fun e => eq (e.trans real.2.1))).trans (real.2.2 i)

theorem genuine_or_stopped (no : ∀ t, M.result x t = false) (low : (M.after x u).head ≤ L)
    (aside : L ∉ J) (safe : ¬AnomalyAt (machine M) ((machine M).after x u) L J)
    (path : Damage M (M.after x u) L J k s h f) (early : k ≤ bound M L J) :
    Faithful M x (u+k) s h f ∨ (M.halted s = true ∧ M.accept s = false) := by
  induction path with
  | begin => exact .inl ⟨rfl,rfl,fun _ => rfl⟩
  | @step t s h f before a read j hj go ih =>
    have time := Nat.le_trans (Nat.le_succ t) early
    rcases ih time with real | stop
    · if done : M.halted s = true then
        rw [M.absorbing s done a]
        exact .inr ⟨done,(congrArg M.accept real.1).symm.trans (no _)⟩
      else
        have mem := must_read (copy M x u) low safe before time done
        exact .inl (accurate real (read mem) go (fun eq => aside (eq ▸ mem)))
    rw [M.absorbing s stop.1 a]
    exact .inr stop

theorem transfer (no : ∀ t, M.result x t = false) (low : (M.after x u).head ≤ L)
    (aside : L ∉ J) (safe : ¬AnomalyAt (machine M) ((machine M).after x u) L J) :
    ¬AnomalyAt M (M.after x u) L J := by
  rintro ⟨k,early,s,h,f,path,_,_,yes,_⟩
  rcases genuine_or_stopped no low aside safe path early with real | stop
  · exact Bool.false_ne_true ((no (u+k)).symm.trans ((congrArg M.accept real.1).trans yes))
  exact Bool.false_ne_true (stop.2.symm.trans yes)

theorem shield (no : ∀ t, M.result x t = false) (h : Shield (machine M) x) : Shield M x := by
  obtain ⟨u,J,small,room,safe⟩ := h
  have low := Nat.le_trans (M.drift x u) (Nat.le_trans (Nat.le_add_right _ _) room)
  rw [count_symbols] at room
  exact ⟨u,J,small,Nat.le_trans (Nat.add_le_add_left (Nat.pow_le_pow_left (Nat.le_succ _) _) u) room,
    transfer no low (fun mem => Nat.lt_irrefl _ (small _ mem)) safe⟩

end PNP.Pure.Tape.TraceBound.Anti.Mask

#print axioms PNP.Pure.Tape.TraceBound.Anti.Mask.count_states
#print axioms PNP.Pure.Tape.TraceBound.Anti.Mask.count_symbols
#print axioms PNP.Pure.Tape.TraceBound.Anti.Mask.extra
#print axioms PNP.Pure.Tape.TraceBound.Anti.Mask.vertex_bound
#print axioms PNP.Pure.Tape.TraceBound.Anti.Mask.translate
#print axioms PNP.Pure.Tape.TraceBound.Anti.Mask.must_read
#print axioms PNP.Pure.Tape.TraceBound.Anti.Mask.accurate
#print axioms PNP.Pure.Tape.TraceBound.Anti.Mask.genuine_or_stopped
#print axioms PNP.Pure.Tape.TraceBound.Anti.Mask.transfer
#print axioms PNP.Pure.Tape.TraceBound.Anti.Mask.shield
