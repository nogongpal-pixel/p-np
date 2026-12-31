import PNP.PureAntiTracker

/-!
# Protecting a fixed set of tape columns

A mode stores the symbols at all listed columns. The state and summary
head are tracked separately. Repeated positions in the list do no harm.
No injectivity assumption on the machine's list of symbols is needed.
-/

namespace PNP.Pure.Tape.TraceBound.Anti

set_option genInjectivity false

variable {Q Γ A : Type} {n L i : Nat} {x : Word n} {M : Machine Q Γ} {J : List Nat}

structure Cache (M : Machine Q Γ) (J : List Nat) (A : Type) where
  entries : List A
  all : ∀ u, u ∈ entries
  eq : DecidableEq A
  count : entries.length = M.symbols.length ^ J.length
  encode : (Nat → Γ) → A
  read : A → Nat → Γ
  law : ∀ f i, i ∈ J → read (encode f) i = f i

def vacant (M : Machine Q Γ) : Cache M [] Unit where
  entries := [()]
  all := fun _ => .head _
  eq := inferInstance
  count := rfl
  encode := fun _ => ()
  read := fun _ _ => M.blank
  law := fun _ _ hit => nomatch hit

def attach (W : Cache M J A) (i : Nat) : Cache M (i::J) (A × Γ) where
  entries := cross Prod.mk M.symbols W.entries
  all := fun u => cross_has Prod.mk (W.all u.1) (M.allSymbols u.2)
  eq := by
    letI := W.eq
    letI := M.symbolEq
    exact inferInstance
  count := by
    rw [cross_size,W.count]
    exact (Nat.pow_succ _ _).symm
  encode := fun f => (W.encode f,f i)
  read := fun u j => if j = i then u.2 else W.read u.1 j
  law := by
    intro f j mem
    if eq : j = i then
      subst j
      exact ite_eq_left rfl
    else
      have old : j ∈ J := by
        cases mem with
        | head => exact (eq rfl).elim
        | tail _ h => exact h
      exact (ite_eq_right eq).trans (W.law _ _ old)

theorem cache_exists (M : Machine Q Γ) (J : List Nat) :
    ∃ A : Type, Nonempty (Cache M J A) := by
  induction J with
  | nil => exact ⟨Unit,⟨vacant M⟩⟩
  | cons i _ ih =>
    obtain ⟨A,⟨W⟩⟩ := ih
    exact ⟨A × Γ,⟨attach W i⟩⟩

def markedWrite (f : Nat → Γ) (h : Nat) (b : Γ) (i : Nat) :=
  if i = h then b else f i

variable (W : Cache M J A)

def track (x : Word n) (unseen : L ∉ J) : Tracker M x L A where
  modes := W.entries
  all := W.all
  eq := W.eq
  initial := W.encode (M.load x).cells
  allows := fun v _ _ i a => i ∈ J → a = W.read v i
  known := by
    intro v s h i a
    rcases Arity.either_mem i J with some | none
    · cases M.symbolEq a (W.read v i) with
      | isTrue yes => exact .inl (fun _ => yes)
      | isFalse no => exact .inr (fun h => no (h some))
    · exact .inl (fun h => (none h).elim)
  load := fun i _ mem => (W.law _ i mem).symm
  update := fun v s h a _ => W.encode (markedWrite (W.read v) h (M.rule s a).write)
  carries := by
    intro v s h a _ _ j _ _
    constructor
    · intro mem
      exact ((W.law _ _ mem).trans (ite_eq_left rfl)).symm
    · intro i _ other b old mem
      have ne : i ≠ h := by
        intro same
        have endAt := other.elim (fun diff => (diff same).elim) id
        exact unseen ((same.trans endAt) ▸ mem)
      exact (old mem).trans ((W.law _ _ mem).trans (ite_eq_right ne)).symm

end PNP.Pure.Tape.TraceBound.Anti

#print axioms PNP.Pure.Tape.TraceBound.Anti.cache_exists
