import PNP.PureSharpCrash

/-!
# Unavoidable address bits

The initial head and the start state are tested at different addresses.
At the odd times before the end of the sweep the unique marker forces
a particular head value, even for a nonfunctional table.
-/

namespace PNP.Pure.Tape.TraceBound.Sharp.Scan

open Universal Universal.TableauProof

variable {n R i h t j : Nat} {x : Word n} {T : Table}

theorem head_origin (size : TableauProof.Fits machine (2^n) R n)
    (start : Starts (code machine R) x) (valid : Evidence x R T)
    (late : 2 ≤ 2^n) (low : i ≤ 2^n) : T 2 0 i 0 0 0 = true ↔ i = 0 := by
  have spec := prefix_program machine start T
  have initial := marked_after machine size spec (port_source _ _ (fun _ => rfl))
    valid.1 valid.2 0 (Nat.zero_le _)
  constructor
  · intro extra
    if eq : i = 0 then exact eq else
      let c : Cfg := ⟨first,i,(machine.load (fullInput x)).cells⟩
      have tagged : Marked machine (ports x R T) (2^n) 0 c := ⟨initial.1,extra,initial.2.2⟩
      exact (restart_bad size spec valid.2 tagged low late rfl
        (.inr ⟨eq,plain (fullInput x) _⟩)).elim
  · intro eq
    subst i
    exact initial.2.1

theorem started (size : TableauProof.Fits machine (2^n) R n)
    (start : Starts (code machine R) x) (valid : Evidence x R T) :
    T 1 0 0 0 0 0 = true :=
  (marked_after machine size (prefix_program machine start T) (port_source _ _ (fun _ => rfl))
    valid.1 valid.2 0 (Nat.zero_le _)).1

theorem not_restart (size : TableauProof.Fits machine (2^n) R n)
    (start : Starts (code machine R) x) (valid : Evidence x R T)
    (pos : 0 < n) (live : 0 < t) (room : t = 2^n ∨ t+2 ≤ 2^n) :
    T 1 t 0 0 0 0 ≠ true := by
  intro extra
  have spec := prefix_program machine start T
  cases room with
  | inl eq =>
    subst t
    have bound := state_le machine size.2.2.2.1 first
    exact Bool.false_ne_true ((answer machine spec bound).mp (valid.2.2.2 _ bound extra))
  | inr left =>
    have early := Nat.le_of_succ_le (Nat.le_of_succ_le left)
    let a := machine.after (fullInput x) t
    let c : Cfg := ⟨first,a.head,a.cells⟩
    have auth := marked_after machine size spec (port_source _ _ (fun _ => rfl))
      valid.1 valid.2 t early
    have tagged : Marked machine (ports x R T) (2^n) t c := ⟨extra,auth.2⟩
    exact restart_bad size spec valid.2 tagged (Nat.le_trans (machine.drift _ t) early)
      left rfl (no_restart (fullInput x) (Nat.lt_add_right _ pos) live)

theorem restart_power (size : TableauProof.Fits machine (2^n) R n)
    (start : Starts (code machine R) x) (valid : Evidence x R T)
    (big : 2 ≤ n) (low : j ≤ n) : T 1 (2^j) 0 0 0 0 ≠ true := by
  refine not_restart size start valid (Nat.le_trans (by decide : 1 ≤ 2) big)
    (Nat.pow_pos (by decide : 0 < 2)) ?_
  if top : j = n then
    left
    rw [top]
  else
    right
    cases j with
    | zero =>
      exact Nat.le_trans (by decide : 2^0+2 ≤ 2^2)
        (Nat.pow_le_pow_right (by decide : 0 < 2) big)
    | succ j =>
      have high : 2 ≤ 2^(j+1) := Nat.pow_le_pow_right (n := 2) (i := 1)
        (by decide) (Nat.succ_le_succ (Nat.zero_le j))
      have step := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.lt_of_le_of_ne low top)
      rw [Nat.pow_succ (m := j+1),Nat.mul_two] at step
      exact Nat.le_trans (Nat.add_le_add_left high _) step

theorem probe_exact (size : TableauProof.Fits machine (2^n) R n)
    (start : Starts (code machine R) x) (valid : Evidence x R T)
    (inside : i < n+n) (early : i*2+1 < 2^n) (low : h ≤ 2^n) :
    T 2 (i*2+1) h 0 0 0 = true ↔ h = i := by
  have spec := prefix_program machine start T
  have auth := marked_after machine size spec (port_source _ _ (fun _ => rfl))
    valid.1 valid.2 (i*2+1) (Nat.le_of_lt early)
  have probed := probing (fullInput x) inside
  constructor
  · intro extra
    if eq : h = i then exact eq else
      let a := machine.after (fullInput x) (i*2+1)
      let c : Cfg := ⟨a.state,h,a.cells⟩
      have tagged : Marked machine (ports x R T) (2^n) (i*2+1) c :=
        ⟨auth.1,extra,auth.2.2⟩
      exact (probe_bad size spec valid.2 tagged low early probed.1
        (probed.2.2.2.1 h eq)).elim
  · intro eq
    subst h
    have head := auth.2.1
    change (ports x R T).head (i*2+1) (machine.after (fullInput x) (i*2+1)).head at head
    rw [probed.2.1] at head
    exact head

end PNP.Pure.Tape.TraceBound.Sharp.Scan

#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.head_origin
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.started
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.not_restart
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.restart_power
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.probe_exact
