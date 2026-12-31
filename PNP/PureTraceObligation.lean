import PNP.PureTraceQuestion

/-!
# Fifteen local queries suffice for one universal obligation

The tuple consists of a source index v, five bounded program indices,
one time t, the head position h, a preserved column i and the candidate
successor head j. There is no requirement that the circuit encode a
functional tableau. All implications of the positive tableau are kept.
-/

namespace PNP.Pure.Tape.TraceBound.Trial

open PNP.Pure.Tape.Universal PNP.Pure.Tape.Universal.TableauProof

structure Labels where
  zero : Nat
  one : Nat
  two : Nat
  three : Nat
  source : Nat
  guess : Nat
  current : Nat
  read : Nat
  next : Nat
  write : Nat

def labels (f : Nat → Nat) (n v q a u b : Nat) : Labels :=
  ⟨f 0,f 1,f 2,f 3,f v,f (n+v),f q,f a,f u,f b⟩

structure Request where
  tag : Nat
  time : Nat
  index : Nat
  symbol : Nat

def ask (l : Labels) (n t h i j : Nat) : Nat → Request
  | 0 => ⟨l.zero,l.source,l.zero,l.zero⟩
  | 1 => ⟨l.two,l.zero,l.zero,l.zero⟩
  | 2 => ⟨l.one,l.zero,l.current,l.zero⟩
  | 3 => ⟨l.three,l.zero,l.source,l.read⟩
  | 4 => ⟨l.three,l.zero,l.guess,l.read⟩
  | 5 => ⟨l.three,l.zero,i,l.read⟩
  | 6 => ⟨l.two,t,h,l.zero⟩
  | 7 => ⟨l.one,t,l.current,l.zero⟩
  | 8 => ⟨l.three,t,h,l.read⟩
  | 9 => ⟨l.one,t+1,l.next,l.zero⟩
  | 10 => ⟨l.three,t+1,h,l.write⟩
  | 11 => ⟨l.two,t+1,j,l.zero⟩
  | 12 => ⟨l.three,t,i,l.read⟩
  | 13 => ⟨l.three,t+1,i,l.read⟩
  | _ => ⟨l.one,2^n,l.current,l.zero⟩

def Request.get (d : Request) (z : Data) := z.cert d.tag d.time d.index d.symbol 0 0

def Rule (z : Data) (o : Nat → Bool) (v q a u b w : Nat)
    (blank moved away : Prop) :=
  o 0 = false ∧ o 1 = true ∧
  (z.flag 0 q → o 2 = true) ∧
  (z.letter (z.input v) a → o 3 = true) ∧
  (z.letter (o 0) a → o 4 = true) ∧
  (z.flag 1 a → blank → o 5 = true) ∧
  (o 6 = true → o 7 = true → o 8 = true → z.program 5 q a u b w = true →
    o 9 = true ∧ o 10 = true ∧ (moved → o 11 = true)) ∧
  (o 6 = true → away → o 12 = true → o 13 = true) ∧
  (o 14 = true → z.flag 4 q)

def Task (z : Data) (n v q a u b w t h i j : Nat) :=
  Rule z (fun r => (ask (labels id n v q a u b) n t h i j r).get z)
    v q a u b w (n+n ≤ i) (Moves h w j) (i ≠ h)

def Obligations (z : Data) (n R : Nat) :=
  ∀ v, v < n → ∀ q, q ≤ R → ∀ a, a ≤ R → ∀ u, u ≤ R → ∀ b, b ≤ R →
  ∀ w, w ≤ R → ∀ t, t < 2^n → ∀ h, h ≤ 2^n → ∀ i, i ≤ 2^n → ∀ j, j ≤ 2^n →
    Task z n v q a u b w t h i j

theorem force {x y : Bool} (h : ¬¬x = y) : x = y := by
  cases x <;> cases y
  · rfl
  · exact (h Bool.false_ne_true).elim
  · exact (h (fun e => Bool.false_ne_true e.symm)).elim
  · rfl

theorem rule_stable {z : Data} {o : Nat → Bool} {v q a u b w : Nat}
    {blank moved away : Prop}
    (ok : ¬¬Rule z o v q a u b w blank moved away) :
    Rule z o v q a u b w blank moved away := by
  have get : ∀ {x y : Bool}, (Rule z o v q a u b w blank moved away → x = y) → x = y :=
    fun {_ _} f => force fun bad => ok fun law => bad (f law)
  exact ⟨get And.left,get (fun l => l.2.1),fun f => get (fun l => l.2.2.1 f),
    fun f => get (fun l => l.2.2.2.1 f),fun f => get (fun l => l.2.2.2.2.1 f),
    fun f g => get (fun l => l.2.2.2.2.2.1 f g),
    fun h s c p =>
      ⟨get (fun l => (l.2.2.2.2.2.2.1 h s c p).1),
       get (fun l => (l.2.2.2.2.2.2.1 h s c p).2.1),
       fun m => get (fun l => (l.2.2.2.2.2.2.1 h s c p).2.2 m)⟩,
    fun h f c => get (fun l => l.2.2.2.2.2.2.2.1 h f c),
    fun s => get (fun l => l.2.2.2.2.2.2.2.2 s)⟩

variable {n R : Nat} {z : Data}

theorem obligations (guess : GuessAt z (zeroWord n)) (table : Tableau z (2^n) R n) :
    Obligations z n R := by
  intro v hv q hq a ha u hu b hb w hw t ht h hh i hi j hj
  have input := (table.1.2.2 a ha).1 v (Nat.le_of_lt hv) hv
  have step := table.2.1 t (Nat.le_of_lt ht) ht
  refine ⟨(guess v hv).trans (Lift.in_word (zeroWord n) hv),table.1.1,table.1.2.1 q hq,
    input.1,input.2,fun f e => (table.1.2.2 a ha).2 f i hi e,?_,
    fun m e => step.2 h hh m i hi e a ha,table.2.2 q hq⟩
  intro m s c e
  have act := step.1 h hh m q hq s a ha c u hu b hb w hw e
  exact ⟨act.1,act.2.1,act.2.2 j hj⟩

theorem tableau_of (pos : 0 < n) (ok : Obligations z n R) :
    GuessAt z (zeroWord n) ∧ Tableau z (2^n) R n := by
  have low : 0 ≤ R := Nat.zero_le _
  have high : 0 ≤ 2^n := Nat.zero_le _
  have early : 0 < 2^n := Nat.pow_pos (Nat.zero_lt_succ _)
  have atZero := fun v hv q hq a ha i hi =>
    ok v hv q hq a ha 0 low 0 low 0 low 0 early 0 high i hi 0 high
  refine ⟨fun v hv => (atZero v hv 0 low 0 low 0 high).1.trans (Lift.in_word (zeroWord n) hv).symm,
    ⟨(atZero 0 pos 0 low 0 low 0 high).2.1,
     fun q hq => (atZero 0 pos q hq 0 low 0 high).2.2.1,?_⟩,?_,
    fun q hq => (atZero 0 pos q hq 0 low 0 high).2.2.2.2.2.2.2.2⟩
  · intro a ha
    refine ⟨?_,fun f i hi => (atZero 0 pos 0 low a ha i hi).2.2.2.2.2.1 f⟩
    intro v _ hv
    have p := atZero v hv 0 low a ha 0 high
    exact ⟨p.2.2.2.1,p.2.2.2.2.1⟩
  · intro t _ ht
    constructor
    · intro h hh head q hq st a ha cell u hu b hb w hw prog
      have one := fun j hj =>
        (ok 0 pos q hq a ha u hu b hb w hw t ht h hh 0 high j hj).2.2.2.2.2.2.1
          head st cell prog
      exact ⟨(one 0 high).1,(one 0 high).2.1,fun j hj => (one j hj).2.2⟩
    · intro h hh head i hi diff a ha
      exact (ok 0 pos 0 low a ha 0 low 0 low 0 low t ht h hh i hi 0 high).2.2.2.2.2.2.2.1
        head diff

theorem evidence_iff {x : Word n} {p : Program (Pin n)} (pos : 0 < n) :
    Evidence x R (decode p) ↔ Obligations (ports x R (decode p)) n R :=
  ⟨fun h => obligations h.1 h.2,tableau_of pos⟩

end PNP.Pure.Tape.TraceBound.Trial

#print axioms PNP.Pure.Tape.TraceBound.Trial.force
#print axioms PNP.Pure.Tape.TraceBound.Trial.rule_stable
#print axioms PNP.Pure.Tape.TraceBound.Trial.obligations
#print axioms PNP.Pure.Tape.TraceBound.Trial.tableau_of
#print axioms PNP.Pure.Tape.TraceBound.Trial.evidence_iff
