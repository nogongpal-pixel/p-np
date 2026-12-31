import PNP.PureSharpCount

/-!
# Exact cost of the two high-bit flags

The bound is sharp for an adapter required to work for every
consumer circuit on every input. It does not assert the same lower
bound for extending one particular positive tableau.
-/

namespace PNP.Pure.Tape.TraceBound.Sharp

variable {n r k c : Nat} {p : Program (Pin n)}

def dark (n : Nat) : Input (Pin n) := fun _ => false

def lit (u : Pin n) : Input (Pin n) := fun j => if j = u then true else false

def atEnd (r : Nat) (d : Fin 6) : Pin r := (d,⟨r,Nat.lt_succ_self _⟩)

def eitherFlag (r : Nat) : Program (Pin r) :=
  .gate .either (atEnd r timeAxis) (atEnd r indexAxis) (.output none)

theorem flag_eval (r k : Nat) (x : Input (Pin n)) :
    output (eitherFlag r) (fold r k x) =
      (high r timeAxis k x || high r indexAxis k x) := by
  have first : fold r k x (atEnd r timeAxis) = high r timeAxis k x :=
    (ite_eq_left (Or.inl rfl)).trans (ite_eq_left rfl)
  have last : fold r k x (atEnd r indexAxis) = high r indexAxis k x :=
    (ite_eq_left (Or.inr rfl)).trans (ite_eq_left rfl)
  exact congr (congrArg Bool.or first) last

theorem flag_dark (r k n : Nat) (d : Fin 6) : high r d k (dark n) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨j,_,_,hit⟩ := (high_iff _ _).mp yes
  exact Bool.false_ne_true ((empty_stream (n+1) j).symm.trans hit)

theorem flag_lit (d : Fin 6) (room : r+(k+1) ≤ n+1) (j : Fin (k+1)) :
    high r d k (lit (slice d room j)) = true := by
  have topBit := Nat.le_of_lt_succ j.isLt
  have upper := Nat.add_le_add_left topBit r
  have valid := Nat.le_trans upper (Nat.le_of_succ_le_succ room)
  exact (high_iff d _).mpr ⟨_,Nat.le_add_right r j.val,upper,
    (bit_ok d _ valid).trans (ite_eq_left rfl)⟩

theorem used {l : List (Pin n)} {u : Pin n} (keep : Hostile.Determines p l)
    (no : output p (dark n) = false) (yes : output p (lit u) = true) : u ∈ l := by
  cases Arity.either_mem u l with
  | inl present => exact present
  | inr absent =>
    have same := keep (dark n) (lit u) fun i hi =>
      (ite_eq_right (show i ≠ u from fun eq => absent (eq ▸ hi))).symm
    exact (Bool.false_ne_true (no.symm.trans (same.trans yes))).elim

theorem flag_lower (width : r+k = n)
    (ok : ∀ x, output p x = output (eitherFlag r) (fold r k x)) :
    k+k+1 ≤ p.size := by
  obtain ⟨l,len,keep⟩ := Hostile.pin_bound p
  have room : r+(k+1) ≤ n+1 := Nat.le_of_eq (congrArg Nat.succ width)
  have no : output p (dark n) = false := by
    rw [ok,flag_eval,flag_dark,flag_dark]
    rfl
  have total := interval_bound room room
    (fun j => used keep no ((ok _).trans ((flag_eval _ _ _).trans
      ((or_bit _ _).mp (.inl (flag_lit _ room j))))))
    (fun j => used keep no ((ok _).trans ((flag_eval _ _ _).trans
      ((or_bit _ _).mp (.inr (flag_lit _ room j))))))
  have count := Nat.le_trans total len
  rw [Nat.succ_add] at count
  exact Nat.le_of_succ_le_succ count

def Adapter (n r k c : Nat) :=
  ∀ p : Program (Pin r), Run (raw n) (fun x => output p (fold r k x)) (p.size + c)

theorem exact_cost (width : r+k = n) : Adapter n r k c ↔ k+k ≤ c := by
  constructor
  · intro works
    obtain ⟨q,len,ok⟩ := works (eitherFlag r)
    have low := Nat.le_trans (flag_lower (p := q) width ok) len
    change k+k+1 ≤ 1+c at low
    rw [Nat.add_comm 1 c] at low
    exact Nat.le_of_succ_le_succ low
  · intro enough p
    exact (fold_run n k p).weaken (Nat.add_le_add_left enough _)

end PNP.Pure.Tape.TraceBound.Sharp

#print axioms PNP.Pure.Tape.TraceBound.Sharp.flag_eval
#print axioms PNP.Pure.Tape.TraceBound.Sharp.flag_dark
#print axioms PNP.Pure.Tape.TraceBound.Sharp.flag_lit
#print axioms PNP.Pure.Tape.TraceBound.Sharp.used
#print axioms PNP.Pure.Tape.TraceBound.Sharp.flag_lower
#print axioms PNP.Pure.Tape.TraceBound.Sharp.exact_cost
