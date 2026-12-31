import PNP.PureMaxObstructionFault

/-!
# One finite test for each pair of natural numbers

The cap C simultaneously controls both machine lists, the exponent
coefficient and constant, and the left endpoint of the window.
Different entries may fail at different lengths.
-/

namespace PNP.Pure.Tape.Peak.Obstruction

open TraceBound Roster

variable {C B D n : Nat} {e : Entry} {F : Family}

def time (C n : Nat) : Nat := 2^(C*n+C)

def Fails (C B : Nat) (e : Entry) : Prop :=
  ∃ n ∈ window B, C < n ∧ Fault e.machine n (time C n)

def Tested (C B : Nat) : Prop := ∀ e ∈ entries C, Fails C B e

def Survives (C B : Nat) : Prop := ∃ e ∈ entries C, ¬Fails C B e

theorem Fails.up (h : Fails C B e) (le : B ≤ D) : Fails C D e := by
  obtain ⟨n,mem,bad⟩ := h
  exact ⟨n,window_mem (Nat.le_trans (Window.in_window mem) le),bad⟩

theorem tested_up (h : Tested C B) (le : B ≤ D) : Tested C D :=
  fun _ mem => (h _ mem).up le

theorem fails_cases (C B : Nat) (e : Entry) : Fails C B e ∨ ¬Fails C B e := by
  induction B with
  | zero =>
    exact .inr fun q => q.elim fun n r =>
      Nat.not_lt_of_ge (Nat.le_trans (Window.in_window r.1) (Nat.zero_le _)) r.2.1
  | succ B ih =>
    rcases ih with bad | no
    · exact .inl (bad.up (Nat.le_succ _))
    have top : (C < B+1 ∧ Fault e.machine (B+1) (time C (B+1))) ∨
        ¬(C < B+1 ∧ Fault e.machine (B+1) (time C (B+1))) := by
      rcases Nat.lt_or_ge C (B+1) with large | early
      · rcases fault_cases e.machine (B+1) (time C (B+1)) with yes | none
        · exact .inl ⟨large,yes⟩
        · exact .inr (fun h => none h.2)
      · exact .inr (fun h => Nat.not_lt_of_ge early h.1)
    rcases top with bad | clear
    · exact .inl ⟨B+1,window_mem (Nat.le_refl _),bad⟩
    · refine .inr ?_
      rintro ⟨n,mem,h⟩
      change n ∈ (B+1)::window B at mem
      cases mem with
      | head => exact clear h
      | tail _ earlier => exact no ⟨n,earlier,h⟩

theorem window_cases (C B : Nat) : Tested C B ∨ Survives C B := by
  unfold Tested Survives
  induction entries C with
  | nil => exact .inl fun _ h => nomatch h
  | cons a tail ih =>
    rcases fails_cases C B a with bad | ok
    · rcases ih with all | ⟨e,mem,safe⟩
      · refine .inl ?_
        intro e mem
        cases mem with
        | head => exact bad
        | tail _ h => exact all _ h
      · exact .inr ⟨e,.tail _ mem,safe⟩
    · exact .inr ⟨a,.head _,ok⟩

theorem survived_iff : Survives C B ↔ ¬Tested C B :=
  ⟨fun h all => h.elim fun _ r => r.2 (all _ r.1),
    fun no => (window_cases C B).elim (fun yes => (no yes).elim) id⟩

theorem tested_iff : Tested C B ↔ ¬Survives C B :=
  ⟨fun test yes => survived_iff.mp yes test,
    fun no => (window_cases C B).elim id (fun yes => (no yes).elim)⟩

def Hit (C : Nat) (e : Entry) : Prop :=
  ∃ n, C < n ∧ Fault e.machine n (time C n)

theorem combine {a : Entry} {l : List Entry}
    (h : Hit C a) (cover : ∃ B, ∀ e ∈ l, Fails C B e) :
    ∃ B, ∀ e ∈ a::l, Fails C B e := by
  obtain ⟨n,large,bad⟩ := h
  obtain ⟨k,all⟩ := cover
  refine ⟨n+k,?_⟩
  intro e mem
  cases mem with
  | head => exact ⟨n,window_mem (Nat.le_add_right _ _),large,bad⟩
  | tail _ h => exact (all _ h).up (Nat.le_add_left _ _)

theorem collect (all : ∀ e ∈ entries C, Hit C e) : ∃ B, Tested C B := by
  unfold Tested
  revert all
  induction entries C with
  | nil => exact fun _ => ⟨0,fun _ h => nomatch h⟩
  | cons a l ih =>
    intro all
    exact combine (all a (.head _)) (ih (fun e mem => all e (.tail _ mem)))

theorem collect_negative (all : ∀ e ∈ entries C, ¬¬Hit C e) : ¬¬∃ B, Tested C B := by
  unfold Tested
  revert all
  induction entries C with
  | nil => exact fun _ no => no ⟨0,fun _ h => nomatch h⟩
  | cons a l ih =>
    intro all none
    exact all a (.head _) fun hit => ih (fun e mem => all e (.tail _ mem))
      (fun cover => none (combine hit cover))

theorem represent (h : InE F) (b : Nat) :
    ∃ C, b < C ∧ ∃ e ∈ entries C, e.machine.Decides (time C) F := by
  obtain ⟨_,_,M,c,d,ok⟩ := h
  let m := M.states.length+M.symbols.length
  let C := m+(c+d)+(b+1)
  have more : b < C := Nat.le_add_left _ _
  have cap : m ≤ C := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have rate : c+d ≤ C := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  have hs := Nat.le_trans (Nat.le_add_right M.states.length M.symbols.length) cap
  have ha := Nat.le_trans (Nat.le_add_left M.symbols.length M.states.length) cap
  obtain ⟨e,mem,same⟩ := complete M hs ha
  have bound : ∀ n, 2^(c*n+d) ≤ time C n := fun n =>
    Nat.pow_le_pow_right (Nat.zero_lt_succ 1)
      (Nat.add_le_add (Nat.mul_le_mul_right n (Nat.le_trans (Nat.le_add_right _ _) rate))
        (Nat.le_trans (Nat.le_add_left _ _) rate))
  have run := later M ok bound
  refine ⟨C,more,e,mem,?_⟩
  intro n x
  have agree := same n x (time C n)
  exact ⟨agree.1.trans (run n x).1,(run n x).2.trans (bit_congr agree.2.symm)⟩

end PNP.Pure.Tape.Peak.Obstruction

#print axioms PNP.Pure.Tape.Peak.Obstruction.Fails.up
#print axioms PNP.Pure.Tape.Peak.Obstruction.tested_up
#print axioms PNP.Pure.Tape.Peak.Obstruction.fails_cases
#print axioms PNP.Pure.Tape.Peak.Obstruction.window_cases
#print axioms PNP.Pure.Tape.Peak.Obstruction.survived_iff
#print axioms PNP.Pure.Tape.Peak.Obstruction.tested_iff
#print axioms PNP.Pure.Tape.Peak.Obstruction.combine
#print axioms PNP.Pure.Tape.Peak.Obstruction.collect
#print axioms PNP.Pure.Tape.Peak.Obstruction.collect_negative
#print axioms PNP.Pure.Tape.Peak.Obstruction.represent
