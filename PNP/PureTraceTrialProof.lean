import PNP.PureTraceTrialPins

/-!
# Equivalence with universal local checks

The reverse implication needs only the absence of a falsifying trial.
Every needed tuple gives a fixed list of circuit inputs. Their recorded
outputs do not depend on any other part of an evaluation witness.
-/

namespace PNP.Pure.Tape.TraceBound.Trial

open PNP.Pure.Tape.Universal

variable {M n R t h i j v q a u b w s base span off : Nat} {z : Word M}
  {x : Word n} {p : Program (Pin n)}

theorem change_blank {d : Data} {o : Nat → Bool} {a₁ a₂ move away : Prop}
    (eq : a₁ ↔ a₂) :
    Rule d o v q a u b w a₁ move away ↔ Rule d o v q a u b w a₂ move away := by
  constructor
  · rintro ⟨g,hh,st,r,y,bl,act,keep,fin⟩
    exact ⟨g,hh,st,r,y,fun flag valid => bl flag (eq.mpr valid),act,keep,fin⟩
  · rintro ⟨g,hh,st,r,y,bl,act,keep,fin⟩
    exact ⟨g,hh,st,r,y,fun flag valid => bl flag (eq.mp valid),act,keep,fin⟩

theorem read_rule (ok : Bounds n R v q a u b w) (echo : Echo z x)
    (good : Binary.Good z s n) {o : Nat → Bool}
    (ans : ∀ r, r < 15 → o r =
      output p ((ask (labels id n v q a u b) n t h i j r).input n)) :
    Rule (view z R) o v q a u b w (FirstBlank (small z s n) n i)
      (Shifted (small z s n 0) h w j) (i ≠ h) ↔
      Task (ports x R (decode p)) n v q a u b w t h i j := by
  refine (change_blank (first_blank good)).trans ?_
  have z0 : small z s n 0 = 0 := good _ (Nat.zero_le _)
  have pg : ∀ d q a u b w, d < 6 → q ≤ R → a ≤ R → u ≤ R → b ≤ R → w ≤ R →
      (view z R).program d q a u b w = (ports x R (decode p)).program d q a u b w := by
    intro d q a u b w hd hq ha hu hb hw
    exact echo _ (Nat.lt_of_lt_of_le (spot_lt hd hq ha hu hb hw) ok.2.1)
  have flag : ∀ k r, k < 6 → r ≤ R → (view z R).program k r 0 0 0 0 =
      (ports x R (decode p)).program k r 0 0 0 0 :=
    fun k r hk hr => pg k r 0 0 0 0 hk hr (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  have dataEq : (view z R).input v = (ports x R (decode p)).input v := echo v ok.2.2.1
  have hq := ok.2.2.2.1
  have ha := ok.2.2.2.2.1
  unfold Rule Data.letter Data.flag
  rw [z0,dataEq,flag 0 q (by decide) hq,flag 2 a (by decide) ha,
    flag 3 a (by decide) ha,flag 1 a (by decide) ha,flag 4 q (by decide) hq,
    pg 5 q a u b w (by decide) hq ha ok.2.2.2.2.2.1 ok.2.2.2.2.2.2.1 ok.2.2.2.2.2.2.2,
    ans 0 (by decide),
    ans 1 (by decide),
    ans 2 (by decide),
    ans 3 (by decide),
    ans 4 (by decide),
    ans 5 (by decide),
    ans 6 (by decide),
    ans 7 (by decide),
    ans 8 (by decide),
    ans 9 (by decide),
    ans 10 (by decide),
    ans 11 (by decide),
    ans 12 (by decide),
    ans 13 (by decide),
    ans 14 (by decide)]
  exact Iff.rfl

theorem checks_of_evidence (echo : Echo z x) (size : headSize R ≤ n) (low : 2 ≤ R)
    (good : Binary.Good z s n) (proof : Evidence x R (decode p))
    (output_ok : ∀ r, r < 15 → Lift.stream z (row base span r + off) =
      output p (pins z n (row base span r))) : Checks z n R s base span off := by
  intro v hv q hq a ha u hu b hb w hw ready inputs
  have ok : Bounds n R v q a u b w := ⟨low,size,hv,hq,ha,hu,hb,hw⟩
  rw [labels_exact ok good] at inputs
  refine (read_rule (p := p) ok echo good (fun r hr =>
    (output_ok r hr).trans (program_respects p (same_of_fits (inputs r hr))))).mpr ?_
  exact obligations proof.1 proof.2 v hv q hq a ha u hu b hb w hw _ ready.1
    _ ready.2.1 _ ready.2.2.1 _ ready.2.2.2

theorem evidence_of_checks (size : headSize R ≤ n) (low : 2 ≤ R)
    (available : ∀ req : Nat → Input (Pin n), ∃ (M : Nat) (z : Word M),
      Echo z x ∧ Binary.Good z s n ∧
      (∀ r, r < 15 → Same (pins z n (row base span r)) (req r) ∧
        Lift.stream z (row base span r + off) = output p (req r)) ∧
      ¬¬Checks z n R s base span off) : Evidence x R (decode p) := by
  have pos := Nat.lt_of_lt_of_le (Nat.zero_lt_succ R) (Nat.le_trans (head_long R) size)
  apply (evidence_iff pos).mpr
  intro v hv q hq a ha u hu b hb w hw t ht h hh i hi j hj
  have ok : Bounds n R v q a u b w := ⟨low,size,hv,hq,ha,hu,hb,hw⟩
  have ready : Ready n t h i j := ⟨ht,hh,hi,hj⟩
  obtain ⟨M,z,echo,good,answers,pass⟩ := available (fun r =>
    (ask (labels id n v q a u b) n t h i j r).input n)
  have inputs := reads_of_same ok ready (fun r hr => (answers r hr).1)
  obtain ⟨time,head,cell,dest⟩ := fields_of_reads inputs
  apply (read_rule (o := resultAt z base span off) ok echo good (fun r hr => (answers r hr).2)).mp
  apply rule_stable
  intro fail
  apply pass
  intro all
  have trial := all v hv q hq a ha u hu b hb w hw
  unfold Local at trial
  rw [time,head,cell,dest,labels_exact ok good] at trial
  exact fail (trial ready inputs)

end PNP.Pure.Tape.TraceBound.Trial

#print axioms PNP.Pure.Tape.TraceBound.Trial.change_blank
#print axioms PNP.Pure.Tape.TraceBound.Trial.read_rule
#print axioms PNP.Pure.Tape.TraceBound.Trial.checks_of_evidence
#print axioms PNP.Pure.Tape.TraceBound.Trial.evidence_of_checks
