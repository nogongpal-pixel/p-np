import PNP.PureArityInputs

/-!
# Finite reachability or an inductive separator

A finite graph with locally decidable edges and targets admits a
constructive dichotomy. The path alternative is a positive existential
and its length is bounded by the length of the supplied vertex list.
-/

namespace PNP.Pure.Tape.TraceBound.Anti

set_option genInjectivity false

variable {A : Type} {P Q : Prop}

def Known (P : Prop) := P ∨ ¬P

theorem known (P : Prop) [Decidable P] : Known P :=
  match (inferInstance : Decidable P) with
  | .isTrue h => .inl h
  | .isFalse h => .inr h

theorem Known.and (p : Known P) (q : Known Q) : Known (P ∧ Q) :=
  p.elim (fun hp => q.elim (fun hq => .inl ⟨hp,hq⟩)
    (fun no => .inr (fun pair => no pair.2))) (fun no => .inr (fun pair => no pair.1))

theorem Known.or (p : Known P) (q : Known Q) : Known (P ∨ Q) :=
  p.elim (fun hp => .inl (.inl hp)) (fun a =>
    q.elim (fun hq => .inl (.inr hq)) (fun b => .inr (fun any => any.elim a b)))

theorem Known.neg (p : Known P) : Known (¬P) :=
  p.elim (fun hp => .inr (fun h => h hp)) Or.inl

theorem bounded_any (l : List A) (P : A → Prop) (check : ∀ v, Known (P v)) :
    (∃ v, v ∈ l ∧ P v) ∨ ∀ v, v ∈ l → ¬P v := by
  induction l with
  | nil => exact .inr (fun _ h => nomatch h)
  | cons a l ih =>
    rcases check a with yes | no
    · exact .inl ⟨a,.head _,yes⟩
    rcases ih with ⟨v,hv,ok⟩ | all
    · exact .inl ⟨v,.tail a hv,ok⟩
    right
    intro v hv
    cases hv with
    | head => exact no
    | tail _ old => exact all _ old

theorem known_any (l : List A) (all : ∀ v, v ∈ l) (P : A → Prop)
    (check : ∀ v, Known (P v)) : Known (∃ v, P v) := by
  rcases bounded_any l P check with ⟨v,_,yes⟩ | no
  · exact .inl ⟨v,yes⟩
  · exact .inr (fun some => some.elim (fun v hit => no _ (all v) hit))

inductive Trail (E : A → A → Prop) (o : A) : Nat → A → Prop where
  | start : Trail E o 0 o
  | more {k : Nat} {v w : A} : Trail E o k v → E v w → Trail E o (k+1) w

def Escape (E : A → A → Prop) (o : A) (B : A → Prop) (n : Nat) :=
  ∃ k, k ≤ n ∧ ∃ v, Trail E o k v ∧ B v

def Barrier (E : A → A → Prop) (o : A) (B : A → Prop) :=
  ∃ S : A → Prop, S o ∧ (∀ v, S v → ¬B v) ∧
    ∀ v w, S v → E v w → S w

theorem reach_bound [DecidableEq A] (V : List A) (all : ∀ v, v ∈ V)
    (E : A → A → Prop) (edges : ∀ v w, Known (E v w))
    (o : A) (B : A → Prop) (bad : ∀ v, Known (B v))
    {m r : Nat} {todo : List A} {S : A → Prop}
    (len : todo.length ≤ m) (loc : ∀ v, ¬S v → v ∈ todo) (first : S o)
    (member : ∀ v, Known (S v)) (reach : ∀ v, S v → ∃ k, k ≤ r ∧ Trail E o k v) :
    Escape E o B (r+m) ∨ Barrier E o B := by
  induction m generalizing r todo S with
  | zero =>
    have done : ∀ v, S v := by
      intro v
      rcases member v with yes | no
      · exact yes
      have h := loc v no
      cases todo with
      | nil => nomatch h
      | cons _ _ => exact (Nat.not_succ_le_zero _ len).elim
    rcases known_any V all B bad with ⟨v,hv⟩ | no
    · obtain ⟨k,le,w⟩ := reach v (done v)
      exact .inl ⟨k,le,v,w,hv⟩
    · exact .inr ⟨S,first,fun v _ h => no ⟨v,h⟩,fun _ w _ _ => done w⟩
  | succ m ih =>
    rcases known_any V all (fun v => S v ∧ B v)
        (fun v => (member v).and (bad v)) with ⟨v,hv,yes⟩ | safe
    · obtain ⟨k,le,w⟩ := reach v hv
      exact .inl ⟨k,Nat.le_trans le (Nat.le_add_right _ _),v,w,yes⟩
    have next := known_any V all (fun v => S v ∧ ∃ w, E v w ∧ ¬S w)
      (fun v => (member v).and (known_any V all _
        (fun w => (edges v w).and (member w).neg)))
    rcases next with ⟨v,hv,w,edge,fresh⟩ | closed
    · obtain ⟨remaining,size,keep⟩ := Arity.remove_one (loc w fresh)
      have shorter : remaining.length ≤ m :=
        Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_of_eq size) len)
      let T := fun a => w = a ∨ S a
      have stay : ∀ a, ¬T a → a ∈ remaining :=
        fun a absent => keep a (loc a (fun h => absent (.inr h))) (fun h => absent (.inl h))
      have hit : ∀ a, T a → ∃ k, k ≤ r+1 ∧ Trail E o k a := by
        intro a h
        rcases h with eq | old
        · subst a
          obtain ⟨k,le,path⟩ := reach v hv
          exact ⟨k+1,Nat.succ_le_succ le,.more path edge⟩
        · obtain ⟨k,le,path⟩ := reach a old
          exact ⟨k,Nat.le_succ_of_le le,path⟩
      have recursed := ih shorter stay (.inr first)
        (fun a => (known (w = a)).or (member a)) hit
      rw [Nat.succ_add] at recursed
      exact recursed
    · right
      refine ⟨S,first,fun v sv h => safe ⟨v,sv,h⟩,?_⟩
      intro v w sv e
      exact (member w).elim id (fun absent => (closed ⟨v,sv,w,e,absent⟩).elim)

theorem reach_or_barrier [DecidableEq A] (V : List A) (all : ∀ v, v ∈ V)
    (E : A → A → Prop) (edges : ∀ v w, Known (E v w))
    (o : A) (B : A → Prop) (bad : ∀ v, Known (B v)) :
    Escape E o B V.length ∨ Barrier E o B := by
  have h := reach_bound V all E edges o B bad (r := 0) (todo := V) (S := fun v => o = v)
    (Nat.le_refl _) (fun v _ => all v) rfl (fun _ => known _)
    (fun _ eq => ⟨0,Nat.le_refl _,eq ▸ Trail.start⟩)
  rw [Nat.zero_add] at h
  exact h

end PNP.Pure.Tape.TraceBound.Anti

#print axioms PNP.Pure.Tape.TraceBound.Anti.known
#print axioms PNP.Pure.Tape.TraceBound.Anti.Known.and
#print axioms PNP.Pure.Tape.TraceBound.Anti.Known.or
#print axioms PNP.Pure.Tape.TraceBound.Anti.Known.neg
#print axioms PNP.Pure.Tape.TraceBound.Anti.bounded_any
#print axioms PNP.Pure.Tape.TraceBound.Anti.known_any
#print axioms PNP.Pure.Tape.TraceBound.Anti.reach_bound
#print axioms PNP.Pure.Tape.TraceBound.Anti.reach_or_barrier
