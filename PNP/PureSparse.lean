import PNP.Sparse
import PNP.PureCircuit

/-!
# The sparse simulation on finite Boolean inputs

Finite search over the wire list supplies decidability of the occupied
colors. The tail is any Boolean-valued monotone test with the stated cover.
-/

namespace PNP.Pure

variable {W K : Type}

def support (x : Input W) : Sparse.Bits W := fun i => x i = true

theorem inspect (P : W → Prop) (dec : ∀ i, Decidable (P i)) (l : List W) :
    (∃ i, i ∈ l ∧ P i) ∨ (∀ i ∈ l, ¬P i) := by
  induction l with
  | nil => exact .inr fun i h => nomatch h
  | cons a xs ih =>
    exact match dec a with
    | .isTrue hp => .inl ⟨a, .head _, hp⟩
    | .isFalse hn => ih.elim
      (fun h => h.elim fun i hi => .inl ⟨i, .tail a hi.1, hi.2⟩)
      (fun none => .inr fun i h =>
        match h with
        | .head _ => hn
        | .tail _ mem => none i mem)

theorem occupied_cases [DecidableEq K] (l : List W) (all : ∀ i, i ∈ l)
    (h : W → K) (x : Input W) (c : K) :
    Sparse.occupied h (support x) c ∨ ¬ Sparse.occupied h (support x) c :=
  (inspect (fun i => x i = true ∧ h i = c) (fun _ => inferInstance) l).elim
    (fun p => p.elim fun i cert => .inl ⟨i, cert.2⟩)
    (fun none => .inr fun p => p.elim fun i hi => none i (all i) hi)

variable {f : Sparse.Bits W → Prop}

theorem sparse_complete [DecidableEq K] (l : List W) (all : ∀ i, i ∈ l)
    (C : Sparse.Rails f) (h : W → K) (x : Input W) :
    f (support x) → Sparse.test C h (support x) :=
  fun fx => ⟨Sparse.occupied h (support x), fun _ hx => hx,
    C.mono (fun i hi => ⟨⟨i, hi, rfl⟩, hi⟩)
      (fun i absent => (occupied_cases l all h x (h i)).elim
        (fun occ => .inr (occ.elim fun j cert =>
          ⟨j, cert.1, cert.2, fun eq => absent (eq ▸ cert.1)⟩)) Or.inl)
      ((C.correct _).mpr fx)⟩

def sparseResult (C : Sparse.Rails f) (H : (W → K) → Prop)
    (outside : Input W → Bool) (x : Input W) :=
  outside x = true ∨ Sparse.combine C H (support x)

theorem sparse_simulation [DecidableEq K] (l : List W) (all : ∀ i, i ∈ l)
    (C : Sparse.Rails f) (hf : Sparse.IsMono f) (H : (W → K) → Prop)
    (outside : Input W → Bool)
    (ho : ∀ x y, Sub x y → outside x = true → outside y = true)
    (cover : ∀ x, outside x = false → ∃ h, H h ∧ Sparse.Separates h (support x)) :
    (∀ x y, Sub x y → sparseResult C H outside x → sparseResult C H outside y) ∧
    ∀ x, sparseResult C H outside x ↔ (outside x = true ∨ f (support x)) :=
  ⟨fun x y sub => Or.imp (ho x y sub) (Sparse.monotone C H (x := support x)
        (y := support y) sub),
   fun x =>
    ⟨fun p => p.elim Or.inl fun branches =>
      match eq : outside x with
      | true => .inl rfl
      | false => .inr ((cover x eq).elim fun h cert =>
          Sparse.soundOn C hf cert.2 (branches h cert.1)),
     fun p => p.elim Or.inl fun fx =>
       .inr fun h _ => sparse_complete l all C h x fx⟩⟩

end PNP.Pure

#print axioms PNP.Pure.sparse_simulation
