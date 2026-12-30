import PNP.PureWindowBit

/-!
# A cofinal, increasing sequence of verifier and decider budgets

Budget d allows d+3 control states and tape symbols, and time
(n+2)^(d+1). This covers all polynomial frames even at length zero.
The length polynomial for a certificate is represented exactly.
-/

namespace PNP.Pure.Tape.Window

open PNP.Pure.Tape.Index

variable {r s : Frame} {F : Family} {q : Nat → Nat} {b i j : Nat}

def budget (d : Nat) : Frame :=
  ⟨d+3,_,(Poly.variableN.add (.constant 2)).power (d+1)⟩

theorem bigger (h : i ≤ j) : Below (budget i) (budget j) :=
  ⟨Nat.add_le_add_right h 3, fun _ =>
    Nat.pow_le_pow_right (Nat.zero_lt_succ _) (Nat.succ_le_succ h)⟩

theorem grow (c : Nat) : c < 2^c := by
  induction c with
  | zero => exact Nat.zero_lt_succ _
  | succ c ih =>
    exact Nat.lt_of_lt_of_le (Nat.succ_lt_succ ih) <|
      Nat.le_trans (Nat.add_le_add_left (Nat.one_le_pow _ _ (Nat.zero_lt_succ 1)) _)
        (Nat.le_of_eq (Nat.mul_two _).symm)

theorem total_bound (poly : Poly q) : ∃ d, ∀ n, q n ≤ (n+2)^d := by
  induction poly with
  | constant c => exact ⟨c,fun n =>
      Nat.le_trans (Nat.le_of_lt (grow c)) (Nat.pow_le_pow_left (Nat.le_add_left 2 n) c)⟩
  | variableN => exact ⟨1,fun n =>
      Nat.le_trans (Nat.le_add_right n 2) (Nat.le_of_eq (Nat.one_mul _).symm)⟩
  | add _ _ left right =>
    obtain ⟨d,hd⟩ := left
    obtain ⟨e,he⟩ := right
    refine ⟨d+e+1,fun n => ?_⟩
    have pos : 0 < n+2 := Nat.zero_lt_succ _
    have lo := Nat.le_trans (hd n) (Nat.pow_le_pow_right pos (Nat.le_add_right d e))
    have hi := Nat.le_trans (he n) (Nat.pow_le_pow_right pos (Nat.le_add_left e d))
    exact Nat.le_trans (Nat.add_le_add lo hi)
      (Nat.le_trans (Nat.le_of_eq (Nat.mul_two _).symm)
        (Nat.mul_le_mul_left _ (Nat.le_add_left 2 n)))
  | mul _ _ left right =>
    exact left.elim fun d hd => right.elim fun e he => ⟨d+e,fun n =>
      Nat.le_trans (Nat.mul_le_mul (hd n) (he n)) (Nat.le_of_eq (powers _ _ _))⟩

theorem covered (r : Frame) : ∃ d, Below r (budget d) :=
  (total_bound r.bound).elim fun d fit =>
  ⟨d+r.cap, Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ 3),
    fun n => Nat.le_trans (fit n) (Nat.pow_le_pow_right (Nat.zero_lt_succ _)
      (Nat.le_succ_of_le (Nat.le_add_right d _)))⟩

theorem NFit.weaken (fit : NFit r q b F) (poly : Poly q) (le : Below r s) :
    NFit s q b F := by
  obtain ⟨Q,Γ,M,size,stop,ok⟩ := fit
  have stable : ∀ n, n ≤ b+q b → ∀ x : Word n,
      (M.after x (s.time n)).state = (M.after x (r.time n)).state :=
    fun n low x => M.stable x (stop n low x) (le.2 n)
  refine ⟨Q,Γ,M,⟨Nat.le_trans size.1 le.1,Nat.le_trans size.2 le.1⟩,
    fun n low x => (congrArg M.halted (stable n low x)).trans (stop n low x),?_⟩
  intro n hn x
  have eq : ∀ y : Word (q n),
      M.result (append x y) (s.time (n + q n)) = M.result (append x y) (r.time (n + q n)) :=
    fun y => congrArg M.accept
      (stable _ (Nat.add_le_add hn (lengths_increase poly hn)) (append x y))
  exact (ok n hn x).trans
    ⟨fun h => h.elim fun y accept => ⟨y,(eq y).trans accept⟩,
     fun h => h.elim fun y accept => ⟨y,(eq y).symm.trans accept⟩⟩

theorem fails_grow {r' s' : Frame} (poly : Poly q) (ver : Below r r') (dec : Below s' s)
    (lose : failsAt r q s b = true) : failsAt r' q s' b = true :=
  (fails_iff _ _ _ _).mpr (((fails_iff _ _ _ _).mp lose).elim fun F hit =>
    ⟨F,hit.1.weaken poly ver,fun fit => hit.2 (fit.weaken dec)⟩)

def trial (e k d b : Nat) : Bool :=
  failsAt (budget e) (clock k) (budget d) b

theorem trial_iff (e k d b : Nat) :
    trial e k d b = true ↔ ∃ F, NFit (budget e) (clock k) b F ∧ ¬DFit (budget d) b F :=
  fails_iff _ _ _ _

theorem trial_grow {e e' k d d' : Nat} (le : e ≤ e') (hi : d' ≤ d)
    (h : trial e k d b = true) : trial e' k d' b = true :=
  fails_grow (clock_poly k) (bigger le) (bigger hi) h

def BitGap := ∃ e k, ∀ d, ¬ ¬ ∃ b, trial e k d b = true

theorem bit_iff : BitGap ↔ FiniteGap := by
  constructor
  · intro gap
    obtain ⟨e,k,all⟩ := gap
    refine ⟨budget e,clock k,clock_poly k,?_⟩
    intro s no
    obtain ⟨d,le⟩ := covered s
    apply all d
    intro yes
    obtain ⟨b,bit⟩ := yes
    obtain ⟨F,fit,miss⟩ := (trial_iff _ _ _ _).mp bit
    exact no ⟨b,F,fit,fun easy => miss (easy.weaken le)⟩
  · intro gap
    obtain ⟨r,q,len,all⟩ := gap
    obtain ⟨e,le⟩ := covered r
    obtain ⟨k,eq⟩ := clock_complete len
    cases eq
    refine ⟨e,k,?_⟩
    intro d no
    apply all (budget d)
    intro yes
    obtain ⟨b,F,fit,miss⟩ := yes
    exact no ⟨b,(trial_iff _ _ _ _).mpr ⟨F,fit.weaken len le,miss⟩⟩

def Arithmetic := ∃ e k, ∀ d, ∃ b, trial e k d b = true

def Obstruction := ∃ e k, ¬ ∃ d, ∀ b, trial e k d b = false

theorem arithmetic_implies (gap : Arithmetic) : BitGap :=
  gap.elim fun e h => h.elim fun k all => ⟨e,k,fun d no => no (all d)⟩

theorem obstruction_iff : Obstruction ↔ BitGap := by
  constructor
  · intro gap
    obtain ⟨e,k,h⟩ := gap
    refine ⟨e,k,?_⟩
    intro d no
    apply h
    refine ⟨d,fun b => ?_⟩
    cases eq : trial e k d b with
    | true => exact (no ⟨b,eq⟩).elim
    | false => rfl
  · intro gap
    obtain ⟨e,k,all⟩ := gap
    refine ⟨e,k,?_⟩
    intro easy
    obtain ⟨d,h⟩ := easy
    exact all d fun hit => hit.elim fun b eq => Bool.noConfusion ((h b).symm.trans eq)

theorem witness_to_obstruction (w : Witness) : Obstruction :=
  obstruction_iff.mpr (bit_iff.mpr (global_to_finite w))

theorem arithmetic_necessity : (¬ ¬ Witness) ↔ ¬ ¬ Obstruction :=
  ⟨fun yes no => yes fun w => no (witness_to_obstruction w),
   fun obs => finite_iff.mpr fun no => obs fun h => no (bit_iff.mp (obstruction_iff.mp h))⟩

theorem obstruction_suffices (gap : Obstruction) : ¬PeqNP :=
  separation_of_windows (bit_iff.mp (obstruction_iff.mp gap))

theorem arithmetic_suffices (gap : Arithmetic) : ¬PeqNP :=
  separation_of_windows (bit_iff.mp (arithmetic_implies gap))

end PNP.Pure.Tape.Window

#print axioms PNP.Pure.Tape.Window.bigger
#print axioms PNP.Pure.Tape.Window.grow
#print axioms PNP.Pure.Tape.Window.total_bound
#print axioms PNP.Pure.Tape.Window.covered
#print axioms PNP.Pure.Tape.Window.NFit.weaken
#print axioms PNP.Pure.Tape.Window.fails_grow
#print axioms PNP.Pure.Tape.Window.trial_iff
#print axioms PNP.Pure.Tape.Window.trial_grow
#print axioms PNP.Pure.Tape.Window.bit_iff
#print axioms PNP.Pure.Tape.Window.arithmetic_implies
#print axioms PNP.Pure.Tape.Window.obstruction_iff
#print axioms PNP.Pure.Tape.Window.witness_to_obstruction
#print axioms PNP.Pure.Tape.Window.arithmetic_necessity
#print axioms PNP.Pure.Tape.Window.obstruction_suffices
#print axioms PNP.Pure.Tape.Window.arithmetic_suffices
