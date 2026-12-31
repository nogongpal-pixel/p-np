import PNP.PurePeakOrder

/-!
# The first failure in the finite order

The logical test is supplied locally. Constructive cases on a list
suffice even though the input predicates have entire streams as arguments.
-/

namespace PNP.Pure.Tape.Peak

open TraceBound Universal Lift

variable {N n m s t i j k a b : Nat}

variable {P : Bits → Prop}


theorem first_list (split : ∀ f, P f ∨ ¬P f) (l : List (Word t)) :
    (∀ x ∈ l, P (stream x)) ∨
    ∃ f, ¬P f ∧ ∀ x ∈ l, Before t (stream x) f → P (stream x) := by
  induction l with
  | nil => exact .inl (fun _ h => by cases h)
  | cons x l ih =>
    rcases split (stream x) with yes | no
    · rcases ih with all | ⟨f,bad,earlier⟩
      · refine .inl ?_
        intro y mem
        cases mem with
        | head => exact yes
        | tail _ h => exact all _ h
      · refine .inr ⟨f,bad,?_⟩
        intro y mem small
        cases mem with
        | head => exact yes
        | tail _ h => exact earlier _ h small
    · have self : Before t (stream x) (stream x) → P (stream x) :=
        fun r => (r.different fun _ _ => rfl).elim
      rcases ih with all | ⟨f,bad,earlier⟩
      · refine .inr ⟨stream x,no,?_⟩
        intro y mem small
        cases mem with
        | head => exact self small
        | tail _ h => exact all _ h
      · have keep : (¬Before t (stream x) f) →
            ∃ g, ¬P g ∧ ∀ y ∈ x::l, Before t (stream y) g → P (stream y) := by
          intro none
          refine ⟨f,bad,?_⟩
          intro y mem small
          cases mem with
          | head => exact (none small).elim
          | tail _ h => exact earlier _ h small
        rcases compare t (stream x) f with lo | hi | same
        · refine .inr ⟨stream x,no,?_⟩
          intro y mem small
          cases mem with
          | head => exact self small
          | tail _ h => exact earlier _ h (small.trans lo)
        · exact .inr (keep hi.reverse)
        · exact .inr (keep fun r => r.different same)

theorem first_failure (split : ∀ f, P f ∨ ¬P f)
    (respect : ∀ f g, Agree t f g → P f → P g) :
    (∀ f, P f) ∨ ∃ f, ¬P f ∧ ∀ g, Before t g f → P g := by
  rcases first_list split (words t) with all | ⟨f,bad,earlier⟩
  · refine .inl ?_
    intro f
    obtain ⟨x,mem,eq⟩ := representative t f
    exact respect _ f eq (all x mem)
  · refine .inr ⟨f,bad,?_⟩
    intro g small
    obtain ⟨x,mem,eq⟩ := representative t g
    exact respect _ g eq (earlier x mem (small.change eq.symm (fun _ _ => rfl)))

def Fits (n : Nat) (f : Bits) (s : Nat) :=
  ∃ p : Program (Fin n), p.size ≤ s ∧ ∀ x, output p x = f (value x)

def Below (n : Nat) (f : Bits) (s : Nat) := ∃ a, a < s ∧ Fits n f a

def Top (n : Nat) (f : Bits) (s : Nat) :=
  (¬Below n f s) ∧ ∀ g, Fits n g s ∧ (Before (2^n) g f → Below n g s)

variable {f g : Bits}

theorem Fits.mono (h : Fits n f s) (le : s ≤ t) : Fits n f t :=
  h.elim fun p ok => ⟨p,Nat.le_trans ok.1 le,ok.2⟩

theorem Fits.change (h : Fits n f s) (eq : Agree (2^n) f g) : Fits n g s :=
  h.elim fun p ok => ⟨p,ok.1,fun x => (ok.2 x).trans (eq _ (value_lt x))⟩

theorem Below.change (h : Below n f s) (eq : Agree (2^n) f g) : Below n g s :=
  h.elim fun a ok => ⟨a,ok.1,ok.2.change eq⟩

theorem Top.change (h : Top n f s) (eq : Agree (2^n) f g) : Top n g s :=
  ⟨fun small => h.1 (small.change eq.symm),
   fun v => ⟨(h.2 v).1,fun e => (h.2 v).2 (e.change (fun _ _ => rfl) eq.symm)⟩⟩

theorem Top.le (h : Top n f s) (small : Fits n f t) : s ≤ t :=
  Nat.le_of_not_lt fun lo => h.1 ⟨t,lo,small⟩

theorem Top.unique (u : Top n f s) (v : Top n g t) : s = t ∧ Agree (2^n) f g := by
  have eq := Nat.le_antisymm (u.le (v.2 f).1) (v.le (u.2 g).1)
  subst t
  refine ⟨rfl,?_⟩
  rcases compare (2^n) f g with lt | gt | same
  · exact (u.1 ((v.2 f).2 lt)).elim
  · exact (v.1 ((u.2 g).2 gt)).elim
  · exact same

theorem reduce_bound (all : ∀ f, Fits n f k)
    (split : ∀ s, s ≤ k → ∀ f, Fits n f s ∨ ¬Fits n f s) :
    ∃ s, s ≤ k ∧ ∃ f, Top n f s := by
  induction k with
  | zero =>
    refine ⟨0,Nat.le_refl _,fun _ => false,?_,?_⟩
    · rintro ⟨_,lt,_⟩
      exact Nat.not_lt_zero _ lt
    · intro g
      refine ⟨all _,?_⟩
      rintro ⟨i,_,_,one,_⟩
      exact (Bool.false_ne_true one).elim
  | succ k ih =>
    have view := split k (Nat.le_succ k)
    rcases first_failure view (t := 2^n) (fun _ _ e h => h.change e) with low | ⟨f,miss,early⟩
    · obtain ⟨s,b,win⟩ := ih low (fun a ha => split a (Nat.le_succ_of_le ha))
      exact ⟨s,Nat.le_succ_of_le b,win⟩
    · refine ⟨k+1,Nat.le_refl _,f,?_,fun g => ⟨all g,?_⟩⟩
      · rintro ⟨_,less,fit⟩
        exact miss (fit.mono (Nat.le_of_lt_succ less))
      · exact fun before => ⟨k,Nat.lt_succ_self _,early g before⟩

theorem top_exists (n : Nat)
    (split : ∀ s, s ≤ 4*2^n → ∀ f, Fits n f s ∨ ¬Fits n f s) :
    ∃ s, s ≤ 4*2^n ∧ ∃ f, Top n f s := by
  apply reduce_bound _ split
  intro f
  obtain ⟨p,sz,ok⟩ := table_bound n f
  exact ⟨p,Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq sz),ok⟩

end PNP.Pure.Tape.Peak

#print axioms PNP.Pure.Tape.Peak.first_list
#print axioms PNP.Pure.Tape.Peak.first_failure
#print axioms PNP.Pure.Tape.Peak.Fits.mono
#print axioms PNP.Pure.Tape.Peak.Fits.change
#print axioms PNP.Pure.Tape.Peak.Below.change
#print axioms PNP.Pure.Tape.Peak.Top.change
#print axioms PNP.Pure.Tape.Peak.Top.le
#print axioms PNP.Pure.Tape.Peak.Top.unique
#print axioms PNP.Pure.Tape.Peak.reduce_bound
#print axioms PNP.Pure.Tape.Peak.top_exists
