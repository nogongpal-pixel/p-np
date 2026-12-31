import PNP.PureChoiceFinite

/-!
# Extending a color on a singleton

When the target has propositional labels, decidability at each individual
window does not itself furnish a Boolean sequence of labels. The exact
principle used here concerns extending a partially specified color to a
constant color. A separate result handles Boolean labels.
-/

namespace PNP.Pure.Tape.Window.Choice

universe u

variable {A : Type u}

/-- The event occurs at most once. -/
def Single (a : Nat → Bool) := ∀ i j, a i = true → a j = true → i = j

/-- A color, decided propositionally at a possible event, admits a
constant extension. Nothing asks whether there is any event. -/
def Extends (a : Nat → Bool) : Prop :=
  ∀ p : Nat → Prop, (∀ i, a i = true → p i ∨ ¬p i) →
    (∀ i, a i = true → p i) ∨ (∀ i, a i = true → ¬p i)

def SingletonChoice : Prop := ∀ a : Nat → Bool, Single a → Extends a

def BooleanChoice : Prop :=
  ∀ a : Nat → Bool, Single a → ∀ g : Nat → Bool,
    (∀ i, a i = true → g i = true) ∨ (∀ i, a i = true → g i = false)

theorem extends_of_split {a : Nat → Bool} (one : Single a)
    (split : (∀ i, a i = false) ∨ ∃ i, a i = true) : Extends a := by
  intro p decideAt
  apply split.elim
  · exact fun no => .inl fun i hi => (Bool.eq_false_iff.mp (no i) hi).elim
  · intro yes
    obtain ⟨i,hi⟩ := yes
    exact (decideAt i hi).elim
      (fun h => .inl fun j hj => one i j hi hj ▸ h)
      (fun h => .inr fun j hj => one i j hi hj ▸ h)

theorem extends_double {a : Nat → Bool} (one : Single a) : ¬ ¬Extends a := by
  intro no
  have none : ∀ i, a i = false := fun i => Bool.eq_false_iff.mpr fun hit =>
    no (extends_of_split one (.inr ⟨i,hit⟩))
  exact no (extends_of_split one (.inl none))

theorem singleton_of_lpo (lpo : LPO) : SingletonChoice :=
  fun a one => extends_of_split one (lpo a)

theorem boolean_of_singleton (pick : SingletonChoice) : BooleanChoice := by
  intro a one g
  have split := pick a one (fun i => g i = true) (fun i _ =>
    if h : g i = true then .inl h else .inr h)
  exact split.elim Or.inl fun no => .inr fun i hi => Bool.eq_false_iff.mpr (no i hi)

theorem boolean_iff : BooleanChoice ↔ LLPO := by
  constructor
  · intro paint a one
    let g := fun i => weave i (fun _ => false) (fun _ => true)
    apply (paint a one g).elim
    · exact fun h => .inl fun i => Bool.eq_false_iff.mpr fun hi =>
        Bool.false_ne_true ((weave_even i _ _).symm.trans (h (i+i) hi))
    · exact fun h => .inr fun i => Bool.eq_false_iff.mpr fun hi =>
        Bool.false_ne_true ((h (i+i+1) hi).symm.trans (weave_odd i _ _))
  · intro llpo a one g
    have apart : ∀ i j, (a i && !g i) = true → (a j && g j) = true → False := by
      intro i j u v
      have left := (and_bit _ _).mpr u
      have right := (and_bit _ _).mpr v
      exact (invert_iff _).mp left.2
        ((congrArg g (one i j left.1 right.1)).trans right.2)
    have split := disjoint_iff.mpr llpo (fun i => a i && !g i) (fun j => a j && g j) apart
    exact split.elim
      (fun h => .inl fun i hi => (not_false _).mp (Bool.eq_false_iff.mpr
        fun miss => Bool.eq_false_iff.mp (h i) ((and_bit _ _).mp ⟨hi,miss⟩)))
      fun h => .inr fun i hi => Bool.eq_false_iff.mpr
        fun hit => Bool.eq_false_iff.mp (h i) ((and_bit _ _).mp ⟨hi,hit⟩)

/-- Compare two nested prefixes using just their first incompatibility.
The two alternatives permit ties at every window. -/
def IncludesAtAll (p q : Nat → Prop) := ∀ b, p b → q b

def firstLoss (t : Nat → Bool) := firstBit (fun n => !t n)

theorem loss_single (t : Nat → Bool) : Single (firstLoss t) :=
  fun _ _ h k => first_unique _ h k

theorem loss_bad {t : Nat → Bool} {b : Nat} (hit : firstLoss t b = true) :
    ¬t b = true :=
  (invert_iff _).mp ((first_iff _ _).mp hit).1

theorem loss_compare (p q : Nat → Prop) (t : Nat → Bool)
    (left : ∀ {i j}, i ≤ j → p j → p i)
    (right : ∀ {i j}, i ≤ j → q j → q i)
    (joint : ∀ b, p b → q b → t b = true)
    (swap : ∀ b, t b = true → (p b ↔ q b))
    (choice : (∀ b, firstLoss t b = true → p b) ∨ (∀ b, firstLoss t b = true → ¬p b)) :
    IncludesAtAll p q ∨ IncludesAtAll q p := by
  apply choice.elim
  · intro yes
    right
    intro b hb
    if ok : t b = true then
      exact (swap b ok).mpr hb
    else
      obtain ⟨i,le,hit⟩ := first_before (a := fun n => !t n) ((invert_iff _).mpr ok)
      exact (loss_bad (t := t) hit (joint i (yes i hit) (right le hb))).elim
  · intro no
    left
    intro b hb
    if ok : t b = true then
      exact (swap b ok).mp hb
    else
      obtain ⟨i,le,hit⟩ := first_before (a := fun n => !t n) ((invert_iff _).mpr ok)
      exact (no i hit (left le hb)).elim

def ComparableOn (l : List A) (p : A → Nat → Prop) :=
  ∀ x ∈ l, ∀ y ∈ l, IncludesAtAll (p x) (p y) ∨ IncludesAtAll (p y) (p x)

theorem greatest (p : A → Nat → Prop) (x : A) (l : List A)
    (pairs : ComparableOn (x::l) p) :
    ∃ z ∈ x::l, ∀ y ∈ x::l, IncludesAtAll (p y) (p z) := by
  induction l generalizing x with
  | nil =>
    refine ⟨x,.head _,fun y hy => ?_⟩
    exact (head_or_tail hy).elim (fun eq _ h => eq ▸ h) fun bad => nomatch bad
  | cons y l ih =>
    obtain ⟨z,mem,best⟩ := ih y fun a ha b hb => pairs a (.tail _ ha) b (.tail _ hb)
    apply (pairs x (.head _) z (.tail _ mem)).elim
    · intro xz
      exact ⟨z,.tail _ mem,fun a ha => (head_or_tail ha).elim
        (fun eq => eq.symm ▸ xz) (best a)⟩
    · intro zx
      exact ⟨x,.head _,fun a ha => (head_or_tail ha).elim
        (fun eq _ h => eq ▸ h) (fun m b h => zx b (best a m b h))⟩

theorem select_by_comparison (l : List A) (p : A → Nat → Prop)
    (pairs : ComparableOn l p) (all : ∀ b, ∃ x ∈ l, p x b) :
    ∃ z ∈ l, ∀ b, p z b := by
  cases l with
  | nil => exact (all 0).elim fun _ h => nomatch h.1
  | cons x l =>
    obtain ⟨z,mem,best⟩ := greatest p x l pairs
    exact ⟨z,mem,fun b => (all b).elim fun a h => best a h.1 b h.2⟩

/-- A row of Boolean observations with a propositional target. -/
def Matches (a : Nat → Bool) (f : Nat → Prop) (b : Nat) :=
  ∀ i, i ≤ b → (f i ↔ a i = true)

def alignBit (a d : Nat → Bool) (b : Nat) :=
  (window b).all fun i => decide (a i = d i)

theorem align_iff (a d : Nat → Bool) (b : Nat) :
    alignBit a d b = true ↔ ∀ i, i ≤ b → a i = d i :=
  (all_iff _ _).trans
    ⟨fun h i le => (truth _).mp (h i (window_mem le)),
     fun h i mem => (truth _).mpr (h i (in_window mem))⟩

theorem align_joint {a d : Nat → Bool} {f : Nat → Prop} {b : Nat}
    (x : Matches a f b) (y : Matches d f b) : alignBit a d b = true :=
  (align_iff _ _ _).mpr fun i le => bool_agree ((x i le).symm.trans (y i le))

theorem align_exchange {a d : Nat → Bool} {f : Nat → Prop} {b : Nat}
    (ok : alignBit a d b = true) : Matches a f b ↔ Matches d f b :=
  ⟨fun h i le => (h i le).trans (bit_congr ((align_iff _ _ _).mp ok i le)),
   fun h i le => (h i le).trans (bit_congr ((align_iff _ _ _).mp ok i le).symm)⟩

def SelectRows : Prop :=
  ∀ {A : Type u} (l : List A) (g : A → Nat → Bool) (f : Nat → Prop),
    (∀ b, ∃ x ∈ l, Matches (g x) f b) → ∃ x ∈ l, ∀ b, Matches (g x) f b

theorem rows_of_singleton (choice : SingletonChoice) : SelectRows.{u} := by
  intro A l g f all
  apply select_by_comparison l (fun x => Matches (g x) f) _ all
  intro x _ y _
  apply loss_compare _ _ (alignBit (g x) (g y))
    (fun le h i hi => h i (Nat.le_trans hi le))
    (fun le h i hi => h i (Nat.le_trans hi le))
    (fun _ => align_joint) (fun _ => align_exchange)
  apply choice _ (loss_single _)
  intro b _
  obtain ⟨z,_,hz⟩ := all b
  if agree : alignBit (g x) (g z) b = true then
    exact .inl ((align_exchange agree).mpr hz)
  else
    exact .inr fun h => agree (align_joint h hz)

theorem singleton_of_rows (rows : SelectRows.{u}) : SingletonChoice := by
  intro a one p detach
  let l : List (ULift.{u} Bool) := [⟨true⟩,⟨false⟩]
  let g : ULift.{u} Bool → Nat → Bool := fun x i => a i && x.down
  let f := fun i => a i = true ∧ p i
  have all : ∀ b, ∃ x ∈ l, Matches (g x) f b := by
    intro b
    if empty : clearBit a b = true then
      have none := (clear_iff _ _).mp empty
      exact ⟨⟨false⟩,.tail _ (.head _),fun i le =>
        ⟨fun h => (Bool.eq_false_iff.mp (none i le) h.1).elim,
         fun h => (Bool.false_ne_true ((and_bit _ _).mpr h).2).elim⟩⟩
    else
      obtain ⟨j,_,hit⟩ := hit_of_unclear empty
      apply (detach j hit).elim
      · intro yes
        exact ⟨⟨true⟩,.head _,fun i _ =>
          ⟨fun h => (and_bit _ _).mp ⟨h.1,rfl⟩,fun h =>
            have hi := ((and_bit _ _).mpr h).1
            ⟨hi,one j i hit hi ▸ yes⟩⟩⟩
      · intro no
        exact ⟨⟨false⟩,.tail _ (.head _),fun i _ =>
          ⟨fun h => (no (one i j h.1 hit ▸ h.2)).elim,
           fun h => (Bool.false_ne_true ((and_bit _ _).mpr h).2).elim⟩⟩
  obtain ⟨⟨x⟩,_,ok⟩ := rows l g f all
  cases x
  · exact .inr fun i hi h =>
      Bool.false_ne_true ((and_bit _ _).mpr ((ok i i (Nat.le_refl _)).mp ⟨hi,h⟩)).2
  · exact .inl fun i hi =>
      ((ok i i (Nat.le_refl _)).mpr ((and_bit _ _).mp ⟨hi,rfl⟩)).2

theorem rows_iff : SelectRows.{u} ↔ SingletonChoice :=
  ⟨singleton_of_rows,rows_of_singleton⟩


end PNP.Pure.Tape.Window.Choice

#print axioms PNP.Pure.Tape.Window.Choice.extends_of_split
#print axioms PNP.Pure.Tape.Window.Choice.extends_double
#print axioms PNP.Pure.Tape.Window.Choice.singleton_of_lpo
#print axioms PNP.Pure.Tape.Window.Choice.boolean_of_singleton
#print axioms PNP.Pure.Tape.Window.Choice.boolean_iff
#print axioms PNP.Pure.Tape.Window.Choice.loss_single
#print axioms PNP.Pure.Tape.Window.Choice.loss_bad
#print axioms PNP.Pure.Tape.Window.Choice.loss_compare
#print axioms PNP.Pure.Tape.Window.Choice.greatest
#print axioms PNP.Pure.Tape.Window.Choice.select_by_comparison
#print axioms PNP.Pure.Tape.Window.Choice.align_iff
#print axioms PNP.Pure.Tape.Window.Choice.align_joint
#print axioms PNP.Pure.Tape.Window.Choice.align_exchange
#print axioms PNP.Pure.Tape.Window.Choice.rows_of_singleton
#print axioms PNP.Pure.Tape.Window.Choice.singleton_of_rows
#print axioms PNP.Pure.Tape.Window.Choice.rows_iff
