import PNP.PureAntiDiagonal

/-!
# A semantic version of the local condition

A region is described with ordinary predicates over modes, states,
positions and letters. The predicates need not be decidable. Finite
truth-table realization is used only under a negation. No choice of a
global characteristic function is made.
-/

namespace PNP.Pure.Tape.TraceBound.Anti

set_option genInjectivity false

open Universal Universal.TableauProof PNP.Pure.Tape.Index

variable {Q Γ A : Type} {L n R t q h i a : Nat} {x : Word n}

def Marker := Nat → Nat → Nat → Nat → Nat → Nat → Prop

def Reflects (L : Nat) (P : Marker) (T : Table) :=
  ∀ d, d ≤ 5 → ∀ t, t ≤ L → ∀ q, q ≤ L → ∀ h, h ≤ L → ∀ i, i ≤ L →
    ∀ a, a ≤ L → (T d t q h i a = true ↔ P d t q h i a)

theorem weak_array (m : Nat) (P : Nat → A → Prop)
    (one : ∀ i, ¬¬∃ a, P i a) : ¬¬∃ f : Nat → A, ∀ i, i ≤ m → P i (f i) := by
  induction m with
  | zero =>
    intro no
    apply one 0
    rintro ⟨b,hb⟩
    refine no ⟨fun _ => b,?_⟩
    intro i hi
    rw [Nat.eq_zero_of_le_zero hi]
    exact hb
  | succ m ih =>
    intro no
    apply ih
    rintro ⟨f,hf⟩
    apply one (m+1)
    rintro ⟨b,hb⟩
    let g (j : Nat) := if j = m+1 then b else f j
    refine no ⟨g,?_⟩
    intro j hj
    rcases Nat.lt_or_eq_of_le hj with early | same
    · unfold g
      rw [ite_eq_right (Nat.ne_of_lt early)]
      exact hf j (Nat.le_of_lt_succ early)
    · subst j
      unfold g
      rw [ite_eq_left rfl]
      exact hb

theorem weak_bit (P : Prop) : ¬¬∃ b : Bool, b = true ↔ P := by
  intro no
  have absent : ¬P := fun h => no ⟨true,fun _ => h,fun _ => rfl⟩
  exact no ⟨false,fun e => (Bool.false_ne_true e).elim,fun h => (absent h).elim⟩

theorem weak_table (P : Marker) (L : Nat) : ¬¬∃ T, Reflects L P T := by
  unfold Reflects
  apply weak_array 5 (fun d (b : Nat → Nat → Nat → Nat → Nat → Bool) =>
    ∀ t, t ≤ L → ∀ s, s ≤ L → ∀ h, h ≤ L → ∀ i, i ≤ L → ∀ a, a ≤ L → (b t s h i a = true ↔ P d t s h i a))
  intro d
  apply weak_array L (fun t (b : Nat → Nat → Nat → Nat → Bool) =>
    ∀ s, s ≤ L → ∀ h, h ≤ L → ∀ i, i ≤ L → ∀ a, a ≤ L → (b s h i a = true ↔ P d t s h i a))
  intro t
  apply weak_array L (fun s (b : Nat → Nat → Nat → Bool) =>
    ∀ h, h ≤ L → ∀ i, i ≤ L → ∀ a, a ≤ L → (b h i a = true ↔ P d t s h i a))
  intro s
  apply weak_array L (fun h (b : Nat → Nat → Bool) =>
    ∀ i, i ≤ L → ∀ a, a ≤ L → (b i a = true ↔ P d t s h i a))
  intro h
  apply weak_array L (fun i (b : Nat → Bool) =>
    ∀ a, a ≤ L → (b a = true ↔ P d t s h i a))
  intro i
  apply weak_array L (fun a (b : Bool) =>
    (b = true ↔ P d t s h i a))
  intro a
  exact weak_bit (P d t s h i a)

def Quiet (M : Machine Q Γ) (s : Q) (a : Γ) :=
  M.accept s = true → M.rule s a ≠ ⟨s,a,.stay⟩

structure Region (M : Machine Q Γ) (x : Word n) (L : Nat) (A : Type) where
  rank : A → Nat
  fits : ∀ v, rank v ≤ L
  injects : ∀ v w, rank v = rank w → v = w
  root : A
  zero : rank root = 0
  onRow : A → Q → Nat → Prop
  possible : A → Q → Nat → Nat → Γ → Prop
  base : onRow root M.start 0
  given : ∀ i, i ≤ L → possible root M.start 0 i ((M.load x).cells i)
  good : ∀ v s h a, h ≤ L → onRow v s h → possible v s h h a → Quiet M s a
  step : ∀ v s h a, h ≤ L → onRow v s h → possible v s h h a →
    ∀ j, j ≤ L → Motion L h (direction (M.rule s a).move) j →
      ∃ w, onRow w (M.rule s a).next j ∧
        possible w (M.rule s a).next j h (M.rule s a).write ∧
        ∀ i, i ≤ L → (i ≠ h ∨ h = L) → ∀ b, possible v s h i b →
          possible w (M.rule s a).next j i b

variable {M : Machine Q Γ} (D : Region M x L A)

def marks : Marker := fun d t q h i a =>
  ∃ v s, D.rank v = t ∧ stateIndex M s = q ∧
    ((d = 1 ∧ D.onRow v s h) ∨
      (d = 3 ∧ ∃ b, symbolIndex M b = a ∧ D.possible v s h i b))

def Shows (z : Data) :=
  ∀ d, d ≤ 5 → ∀ t, t ≤ L → ∀ q, q ≤ L → ∀ h, h ≤ L → ∀ i, i ≤ L →
    ∀ a, a ≤ L → (z.cert d t q h i a = true ↔ marks D d t q h i a)

variable {z : Data}

theorem shows {T : Table} (reflects : Reflects L (marks D) T)
    (wr : Written z L T) : Shows D z :=
  fun _ hd _ ht _ hq _ hh _ hi _ ha =>
    (bit_congr (wr _ _ _ _ _ _ (Nat.lt_succ_of_le hd) ht hq hh hi ha)).trans
      (reflects _ hd _ ht _ hq _ hh _ hi _ ha)

theorem state_same {s u : Q} (eq : stateIndex M s = stateIndex M u) : s = u :=
  @Roster.address_injective Q M.stateEq s u M.states (M.allStates s) (M.allStates u) eq

theorem letter_same {b y : Γ} (eq : symbolIndex M b = symbolIndex M y) : b = y :=
  @Roster.address_injective Γ M.symbolEq b y M.symbols (M.allSymbols b) (M.allSymbols y) eq

theorem row_read (wr : Shows D z) (ht : t ≤ L) (hq : q ≤ L) (hh : h ≤ L) :
    Live z t q h ↔ ∃ v s, D.rank v = t ∧ stateIndex M s = q ∧ D.onRow v s h := by
  apply (wr 1 (by decide) t ht q hq h hh 0 (Nat.zero_le _) 0 (Nat.zero_le _)).trans
  constructor
  · rintro ⟨v,s,vt,sq,onRow | other⟩
    · exact ⟨v,s,vt,sq,onRow.2⟩
    · exact Nat.noConfusion (Nat.succ.inj other.1)
  · rintro ⟨v,s,vt,sq,onRow⟩
    exact ⟨v,s,vt,sq,.inl ⟨rfl,onRow⟩⟩

theorem cell_read (wr : Shows D z) {v : A} {s : Q}
    (hq : stateIndex M s ≤ L) (hh : h ≤ L) (hi : i ≤ L) (ha : a ≤ L) :
    Has z (D.rank v) (stateIndex M s) h i a ↔
      ∃ b, symbolIndex M b = a ∧ D.possible v s h i b := by
  apply (wr 3 (by decide) _ (D.fits v) _ hq _ hh _ hi _ ha).trans
  constructor
  · rintro ⟨w,u,eq,same,first | hit⟩
    · exact Nat.noConfusion (Nat.succ.inj first.1)
    · have mode := D.injects _ _ eq
      have state := state_same same
      subst w u
      exact hit.2
  · rintro ⟨b,num,allowed⟩
    exact ⟨v,s,rfl,rfl,.inr ⟨rfl,b,num,allowed⟩⟩

end PNP.Pure.Tape.TraceBound.Anti

#print axioms PNP.Pure.Tape.TraceBound.Anti.weak_array
#print axioms PNP.Pure.Tape.TraceBound.Anti.weak_bit
#print axioms PNP.Pure.Tape.TraceBound.Anti.weak_table
#print axioms PNP.Pure.Tape.TraceBound.Anti.shows
#print axioms PNP.Pure.Tape.TraceBound.Anti.state_same
#print axioms PNP.Pure.Tape.TraceBound.Anti.letter_same
#print axioms PNP.Pure.Tape.TraceBound.Anti.row_read
#print axioms PNP.Pure.Tape.TraceBound.Anti.cell_read
