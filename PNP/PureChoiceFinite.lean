import PNP.PureChoiceStreams

/-!
# Three finite verdicts for decreasing Boolean tests

Choosing one member that survives all windows, extracting a failed window
when no member survives, and deciding between these two outcomes have
separate constructive strengths. The reversals need only two candidates,
one candidate, and one candidate respectively.
-/

namespace PNP.Pure.Tape.Window.Choice

universe u

variable {A : Type u}

def Decreasing (g : A → Nat → Bool) : Prop :=
  ∀ x {m n}, m ≤ n → g x n = true → g x m = true

def Covered (l : List A) (g : A → Nat → Bool) (b : Nat) : Prop :=
  ∃ x ∈ l, g x b = true

def Selected (l : List A) (g : A → Nat → Bool) : Prop :=
  ∃ x ∈ l, ∀ b, g x b = true

def SelectForever : Prop :=
  ∀ {A : Type u} (l : List A) (g : A → Nat → Bool), Decreasing g →
    (∀ b, Covered l g b) → Selected l g

def FindFailure : Prop :=
  ∀ {A : Type u} (l : List A) (g : A → Nat → Bool), Decreasing g →
    ¬Selected l g → ∃ b, ¬Covered l g b

def Dichotomy : Prop :=
  ∀ {A : Type u} (l : List A) (g : A → Nat → Bool), Decreasing g →
    Selected l g ∨ ∃ b, ¬Covered l g b

def liveBit (l : List A) (g : A → Nat → Bool) (b : Nat) := l.any fun x => g x b

theorem head_or_tail {x y : A} {l : List A} (mem : x ∈ y::l) : x = y ∨ x ∈ l :=
  match mem with
  | .head _ => .inl rfl
  | .tail _ prev => .inr prev

theorem cover_cons (x : A) (l : List A) (g : A → Nat → Bool) (b : Nat) :
    Covered (x::l) g b ↔ g x b = true ∨ Covered l g b :=
  ⟨fun h => h.elim fun y hy => (head_or_tail hy.1).elim
     (fun eq => .inl (eq ▸ hy.2)) (fun mem => .inr ⟨y,mem,hy.2⟩),
   fun h => h.elim (fun hit => ⟨x,.head _,hit⟩)
     fun tail => tail.elim fun y hy => ⟨y,.tail _ hy.1,hy.2⟩⟩

theorem live_iff (l : List A) (g : A → Nat → Bool) (b : Nat) :
    liveBit l g b = true ↔ Covered l g b := by
  induction l with
  | nil => exact ⟨fun h => (nomatch h),fun h => h.elim fun _ hy => nomatch hy.1⟩
  | cons x l ih =>
    exact (or_bit _ _).symm.trans <| Iff.trans
      ⟨fun h => h.elim Or.inl (fun k => .inr (ih.mp k)),
       fun h => h.elim Or.inl (fun k => .inr (ih.mpr k))⟩ (cover_cons x l g b).symm

theorem select_of_llpo (llpo : LLPO) : SelectForever.{u} := by
  intro A l g down all
  induction l with
  | nil => exact (all 0).elim fun _ hy => nomatch hy.1
  | cons x l ih =>
    have apart : ∀ m n, (!g x m) = true → (!liveBit l g n) = true → False := by
      intro m n miss rest
      apply ((cover_cons _ _ _ _).mp (all (m+n))).elim
      · exact fun hx => (invert_iff _).mp miss (down x (Nat.le_add_right _ _) hx)
      · intro tail
        obtain ⟨y,mem,hy⟩ := tail
        exact (invert_iff _).mp rest ((live_iff _ _ _).mpr
          ⟨y,mem,down y (Nat.le_add_left _ _) hy⟩)
    have split := disjoint_iff.mpr llpo (fun b => !g x b) (fun b => !liveBit l g b) apart
    exact split.elim
      (fun yes => ⟨x,.head _,fun b => (not_false _).mp (yes b)⟩)
      fun next => (ih (fun b => (live_iff _ _ _).mp ((not_false _).mp (next b)))).elim
        fun y hy => ⟨y,.tail _ hy.1,hy.2⟩

theorem llpo_of_select (choose : SelectForever.{u}) : LLPO := by
  apply disjoint_iff.mp
  intro a b apart
  let streams : ULift.{u} Bool → Nat → Bool := fun i => if i.down then a else b
  let g := fun i n => clearBit (streams i) n
  let l : List (ULift.{u} Bool) := [⟨true⟩,⟨false⟩]
  have down : Decreasing g := fun i _ _ le h => clear_down (streams i) le h
  have all : ∀ n, Covered l g n := by
    intro n
    if ok : clearBit a n = true then
      exact ⟨⟨true⟩,.head _,ok⟩
    else
      obtain ⟨i,_,hit⟩ := hit_of_unclear ok
      exact ⟨⟨false⟩,.tail _ (.head _),(clear_iff b n).mpr fun j _ =>
        Bool.eq_false_iff.mpr (apart i j hit)⟩
  obtain ⟨⟨i⟩,_,yes⟩ := choose l g down all
  cases i
  · exact .inr fun n => (clear_iff b n).mp (yes n) n (Nat.le_refl _)
  · exact .inl fun n => (clear_iff a n).mp (yes n) n (Nat.le_refl _)

theorem select_iff : SelectForever.{u} ↔ LLPO :=
  ⟨llpo_of_select,select_of_llpo⟩

/-- Uniformize finitely many upward-closed existence statements. -/
theorem common_bound (l : List A) (p : A → Nat → Prop)
    (up : ∀ x {m n}, m ≤ n → p x m → p x n)
    (each : ∀ x ∈ l, ∃ n, p x n) : ∃ b, ∀ x ∈ l, p x b := by
  induction l with
  | nil => exact ⟨0,fun _ h => nomatch h⟩
  | cons x l ih =>
    obtain ⟨m,first⟩ := each x (.head _)
    obtain ⟨n,rest⟩ := ih (fun y hy => each y (.tail _ hy))
    exact ⟨m+n,fun y hy => (head_or_tail hy).elim
      (fun eq => eq.symm ▸ up x (Nat.le_add_right _ _) first)
      (fun mem => up y (Nat.le_add_left _ _) (rest y mem))⟩

theorem finite_double (l : List A) (p : A → Prop)
    (each : ∀ x ∈ l, ¬ ¬p x) : ¬ ¬∀ x ∈ l, p x := by
  induction l with
  | nil => exact fun no => no fun _ h => nomatch h
  | cons x l ih =>
    exact fun no => each x (.head _) fun first =>
      ih (fun y hy => each y (.tail _ hy)) fun rest =>
        no fun y hy => (head_or_tail hy).elim (fun eq => eq.symm ▸ first) (rest y)

theorem miss_double {a : Nat → Bool} (h : ¬∀ n, a n = true) : ¬ ¬∃ n, (!a n) = true :=
  fun no => h fun n => (not_false _).mp (Bool.eq_false_iff.mpr (fun hit => no ⟨n,hit⟩))

theorem missing_bound (l : List A) (g : A → Nat → Bool) (down : Decreasing g)
    (each : ∀ x ∈ l, ∃ n, (!g x n) = true) : ∃ b, ¬Covered l g b := by
  have up : ∀ x {m n}, m ≤ n → (!g x m) = true → (!g x n) = true :=
    fun x _ _ le miss => (invert_iff _).mpr fun h =>
      (invert_iff _).mp miss (down x le h)
  obtain ⟨b,all⟩ := common_bound l (fun x n => (!g x n) = true) up each
  exact ⟨b,fun cover => cover.elim fun x hx => (invert_iff _).mp (all x hx.1) hx.2⟩

theorem select_double (l : List A) (g : A → Nat → Bool) (down : Decreasing g)
    (all : ∀ b, Covered l g b) : ¬ ¬Selected l g := by
  intro none
  apply finite_double l (fun x => ∃ n, (!g x n) = true)
  · exact fun x hx => miss_double fun forever => none ⟨x,hx,forever⟩
  · exact fun each => (missing_bound l g down each).elim fun b bad => bad (all b)

theorem failure_of_markov (mp : Markov) : FindFailure.{u} :=
  fun l g down none => missing_bound l g down fun x hx =>
    mp (fun n => !g x n) (miss_double fun forever => none ⟨x,hx,forever⟩)

theorem markov_of_failure (fail : FindFailure.{u}) : Markov := by
  intro a pos
  let l : List (ULift.{u} Bool) := [⟨true⟩]
  let g : ULift.{u} Bool → Nat → Bool := fun _ => clearBit a
  have down : Decreasing g := fun _ _ _ le h => clear_down a le h
  have none : ¬Selected l g := fun h => h.elim fun _ hx =>
    pos fun yes => yes.elim fun i hi =>
      Bool.eq_false_iff.mp ((clear_iff a i).mp (hx.2 i) i (Nat.le_refl _)) hi
  obtain ⟨b,miss⟩ := fail l g down none
  exact (hit_of_unclear (a := a) (n := b) (fun h => miss ⟨⟨true⟩,.head _,h⟩)).elim
    fun i hi => ⟨i,hi.2⟩

theorem failure_iff : FindFailure.{u} ↔ Markov :=
  ⟨markov_of_failure,failure_of_markov⟩

theorem dichotomy_of_lpo (lpo : LPO) : Dichotomy.{u} := by
  intro A l g down
  have split : Disjoint := fun a _ apart => (lpo a).elim Or.inl
    fun h => h.elim fun i hi => .inr fun j => Bool.eq_false_iff.mpr (apart i j hi)
  exact (lpo (fun n => !liveBit l g n)).elim
    (fun yes => .inl (select_of_llpo (disjoint_iff.mp split) l g down
      (fun n => (live_iff _ _ _).mp ((not_false _).mp (yes n)))))
    fun no => no.elim fun n hn =>
      .inr ⟨n,fun h => (invert_iff _).mp hn ((live_iff _ _ _).mpr h)⟩

theorem lpo_of_dichotomy (either : Dichotomy.{u}) : LPO := by
  intro a
  let l : List (ULift.{u} Bool) := [⟨true⟩]
  let g : ULift.{u} Bool → Nat → Bool := fun _ => clearBit a
  have down : Decreasing g := fun _ _ _ le h => clear_down a le h
  apply (either l g down).elim
  · exact fun yes => yes.elim fun _ hx =>
      .inl fun i => (clear_iff a i).mp (hx.2 i) i (Nat.le_refl _)
  · intro no
    obtain ⟨b,miss⟩ := no
    exact (hit_of_unclear (a := a) (n := b) (fun h => miss ⟨⟨true⟩,.head _,h⟩)).elim
      fun i hi => .inr ⟨i,hi.2⟩

theorem dichotomy_iff : Dichotomy.{u} ↔ LPO :=
  ⟨lpo_of_dichotomy,dichotomy_of_lpo⟩


end PNP.Pure.Tape.Window.Choice

#print axioms PNP.Pure.Tape.Window.Choice.head_or_tail
#print axioms PNP.Pure.Tape.Window.Choice.cover_cons
#print axioms PNP.Pure.Tape.Window.Choice.live_iff
#print axioms PNP.Pure.Tape.Window.Choice.select_of_llpo
#print axioms PNP.Pure.Tape.Window.Choice.llpo_of_select
#print axioms PNP.Pure.Tape.Window.Choice.select_iff
#print axioms PNP.Pure.Tape.Window.Choice.common_bound
#print axioms PNP.Pure.Tape.Window.Choice.finite_double
#print axioms PNP.Pure.Tape.Window.Choice.miss_double
#print axioms PNP.Pure.Tape.Window.Choice.missing_bound
#print axioms PNP.Pure.Tape.Window.Choice.select_double
#print axioms PNP.Pure.Tape.Window.Choice.failure_of_markov
#print axioms PNP.Pure.Tape.Window.Choice.markov_of_failure
#print axioms PNP.Pure.Tape.Window.Choice.failure_iff
#print axioms PNP.Pure.Tape.Window.Choice.dichotomy_of_lpo
#print axioms PNP.Pure.Tape.Window.Choice.lpo_of_dichotomy
#print axioms PNP.Pure.Tape.Window.Choice.dichotomy_iff
