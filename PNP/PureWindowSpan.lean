import PNP.PureWindowReversal

/-!
# Simultaneous tails and finite intervals

After one common cutoff all the active verifier entries halt at every
length. Constructively the existence of this cutoff is double negated.
With actual hits for every decider budget, intervals as long as any
prescribed function are available without any double negations.
-/

namespace PNP.Pure.Tape.Window

open PNP.Pure.Tape.Roster PNP.Pure.Tape.Index

variable {r s : Frame} {q : Nat → Nat} {e k d a b : Nat}

def Plateau (r : Frame) (q : Nat → Nat) (a : Nat) :=
  ∀ b, a ≤ b → alive r q a ≤ alive r q b

theorem plateau_aux (r : Frame) (q : Nat → Nat) (t : Nat) :
    ∀ a, alive r q a ≤ t → ¬ ¬ ∃ b, Plateau r q b := by
  induction t with
  | zero =>
    exact fun a h no => no ⟨a,fun _ _ => Nat.le_trans h (Nat.zero_le _)⟩
  | succ t ih =>
    intro a h no
    apply no
    refine ⟨a,fun b _ => Nat.le_of_not_lt ?_⟩
    intro lt
    exact ih b (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le lt h)) no

theorem plateau (r : Frame) (q : Nat → Nat) : ¬ ¬ ∃ a, Plateau r q a :=
  plateau_aux r q _ 0 (count_cap r q 0 _)

theorem Plateau.beyond (stable : Plateau r q a) (poly : Poly q) (low : a ≤ b) :
    Plateau r q b :=
  fun c le => Nat.le_trans (nonincrease r poly low) (stable c (Nat.le_trans low le))

theorem Plateau.legal (stable : Plateau r q a) (poly : Poly q)
    {v : Entry} (mem : v ∈ entries r.cap) (ok : active r q a v = true) :
    ∀ n, Stops v.machine r n := by
  intro n
  have le : a ≤ a+n := Nat.le_add_right _ _
  have later := survives poly le (stable _ le) mem ok
  have bound : n ≤ a+n + q (a+n) :=
    Nat.le_trans (Nat.le_add_left n a) (Nat.le_add_right _ _)
  exact fun i low => (stops_iff _ _ _).mp later i (Nat.le_trans low bound)

theorem Plateau.global (stable : Plateau r q a) (poly : Poly q)
    {v : Entry} (mem : v ∈ entries r.cap) (ok : active r q a v = true) :
    InNP (shownBy v r q) :=
  have legal := stable.legal poly mem ok
  ⟨fun n x => v.machine.result x (r.time n) = true,q,
    ⟨_,_,v.machine,r.time,r.bound,fun n x => ⟨legal n n (Nat.le_refl _) x,Iff.rfl⟩⟩,
    poly,fun n x => verify_iff _ _ _ n x⟩

theorem Plateau.after (stable : Plateau r q a) (poly : Poly q)
    (low : a ≤ b) (hit : failsAt r q s b = true) :
    ∃ v ∈ entries r.cap, InNP (shownBy v r q) ∧
      ∀ c, b ≤ c → ¬ DFit s c (shownBy v r q) := by
  obtain ⟨F,fit,miss⟩ := (fails_iff _ _ _ _).mp hit
  obtain ⟨v,mem,stop,agree⟩ := fit.entry
  have np := (stable.beyond poly low).global poly mem ((stops_iff _ _ _).mpr stop)
  exact ⟨v,mem,np,fun _ le easy => miss ((easy.restrict le).transfer agree)⟩

theorem fixed_tail (hits : ∀ d, ¬ ¬ ∃ b, trial e k d b = true) (d : Nat) :
    ¬ ¬ ∃ a, ∀ b, a ≤ b → trial e k d b = true := by
  intro no
  apply plateau (budget e) (clock k)
  intro t
  obtain ⟨a,stable⟩ := t
  apply hits (d+2^(a+1))
  intro h
  obtain ⟨b,bit⟩ := h
  have low := Nat.le_of_lt (not_earlier bit (Nat.le_add_left _ _))
  have keep := stable.beyond (clock_poly k) low
  have miss : trial e k d b = true := trial_grow (Nat.le_refl _) (Nat.le_add_right _ _) bit
  exact no ⟨b,fun _ le => holds_later (clock_poly k) le (keep _ le) miss⟩

theorem tail_iff : Persistent ↔ BitGap :=
  ⟨persistent_implies,fun h => h.elim fun e he => he.elim fun k all =>
    ⟨e,k,fixed_tail all⟩⟩

theorem span_aux (hits : ∀ d, ∃ b, trial e k d b = true) (d : Nat) (f : Nat → Nat)
    (t : Nat) : ∀ i, alive (budget e) (clock k) i ≤ t →
      ∃ b, i < b ∧ trial e k d b = true ∧
        alive (budget e) (clock k) b ≤ alive (budget e) (clock k) (b+f b) := by
  induction t with
  | zero =>
    intro i stock
    obtain ⟨b,low,bit⟩ := arbitrary_start hits d i
    exact ⟨b,low,bit,Nat.le_trans (nonincrease _ (clock_poly k) (Nat.le_of_lt low))
      (Nat.le_trans stock (Nat.zero_le _))⟩
  | succ t ih =>
    intro i stock
    obtain ⟨b,low,bit⟩ := arbitrary_start hits d i
    rcases Nat.lt_or_ge (alive (budget e) (clock k) (b+f b))
        (alive (budget e) (clock k) b) with drop | stay
    · have tall := Nat.le_trans (nonincrease _ (clock_poly k) (Nat.le_of_lt low)) stock
      obtain ⟨c,hc,ok⟩ := ih (b+f b) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le drop tall))
      exact ⟨c,Nat.lt_trans (Nat.lt_of_lt_of_le low (Nat.le_add_right _ _)) hc,ok⟩
    · exact ⟨b,low,bit,stay⟩

theorem long_span (hits : ∀ d, ∃ b, trial e k d b = true) (d i : Nat) (f : Nat → Nat) :
    ∃ b, i < b ∧ ∃ v ∈ entries (budget e).cap,
      NFit (budget e) (clock k) (b+f b) (shownBy v (budget e) (clock k)) ∧
      ¬DFit (budget d) b (shownBy v (budget e) (clock k)) := by
  obtain ⟨b,low,bit,keep⟩ := span_aux hits d f _ i (count_cap _ _ _ _)
  obtain ⟨F,fit,miss⟩ := (trial_iff _ _ _ _).mp bit
  obtain ⟨v,mem,stop,agree⟩ := fit.entry
  have ok := survives (clock_poly k) (Nat.le_add_right b (f b)) keep mem
    ((stops_iff _ _ _).mpr stop)
  exact ⟨b,low,v,mem,shownBy_fit mem ((stops_iff _ _ _).mp ok),
    fun easy => miss (easy.transfer agree)⟩

def Spans :=
  ∃ e k, ∀ d i (f : Nat → Nat), ∃ b, i < b ∧
    ∀ c, b ≤ c → c ≤ b+f b → ∀ j, j ≤ d → trial e k j c = true

theorem spans_iff : Spans ↔ Arithmetic := by
  constructor
  · intro gap
    obtain ⟨e,k,all⟩ := gap
    refine ⟨e,k,fun d => ?_⟩
    obtain ⟨b,_,span⟩ := all d 0 (fun _ => 0)
    exact ⟨b,span b (Nat.le_refl _) (Nat.le_refl _) d (Nat.le_refl _)⟩
  · intro gap
    obtain ⟨e,k,hits⟩ := gap
    refine ⟨e,k,fun d i f => ?_⟩
    obtain ⟨b,low,v,_,ok,miss⟩ := long_span hits d i f
    refine ⟨b,low,fun c le hi j small => (trial_iff _ _ _ _).mpr ?_⟩
    exact ⟨_,ok.restrict (clock_poly k) hi,
      fun easy => miss ((easy.restrict le).weaken (bigger small))⟩

end PNP.Pure.Tape.Window

#print axioms PNP.Pure.Tape.Window.plateau_aux
#print axioms PNP.Pure.Tape.Window.plateau
#print axioms PNP.Pure.Tape.Window.Plateau.beyond
#print axioms PNP.Pure.Tape.Window.Plateau.legal
#print axioms PNP.Pure.Tape.Window.Plateau.global
#print axioms PNP.Pure.Tape.Window.Plateau.after
#print axioms PNP.Pure.Tape.Window.fixed_tail
#print axioms PNP.Pure.Tape.Window.tail_iff
#print axioms PNP.Pure.Tape.Window.span_aux
#print axioms PNP.Pure.Tape.Window.long_span
#print axioms PNP.Pure.Tape.Window.spans_iff
