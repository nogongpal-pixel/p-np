import Std

/-!
# Colouring compression on sparse Boolean inputs

We use propositions for bits. An assignment is its support predicate.
The semantic statement abstracts a monotone circuit on two sets of input
wires. No circuit-size or asymptotic assertion is built into the hypotheses.
-/

namespace PNP.Sparse

variable {ι κ : Type}

abbrev Bits (ι : Type) := ι → Prop

def Sub (x y : Bits ι) : Prop := ∀ i, x i → y i

def IsMono (f : Bits ι → Prop) : Prop :=
  ∀ {x y}, Sub x y → f x → f y

def Separates (h : ι → κ) (y : Bits ι) : Prop :=
  ∀ {i j}, y i → y j → h i = h j → i = j

structure Rails (f : Bits ι → Prop) where
  eval : Bits ι → Bits ι → Prop
  correct : ∀ x, eval x (fun i => ¬ x i) ↔ f x
  mono : ∀ {p p' q q'}, Sub p p' → Sub q q' → eval p q → eval p' q'

def occupied (h : ι → κ) (x : Bits ι) : Bits κ :=
  fun c => ∃ i, x i ∧ h i = c

def pos (h : ι → κ) (u : Bits κ) (x : Bits ι) : Bits ι :=
  fun i => u (h i) ∧ x i

def neg (h : ι → κ) (u : Bits κ) (x : Bits ι) : Bits ι :=
  fun i => ¬ u (h i) ∨ ∃ j, x j ∧ h j = h i ∧ j ≠ i

variable {f : Bits ι → Prop}

def test (C : Rails f) (h : ι → κ) (x : Bits ι) : Prop :=
  ∃ u : Bits κ, Sub u (occupied h x) ∧ C.eval (pos h u x) (neg h u x)

def combine (C : Rails f) (H : (ι → κ) → Prop) (x : Bits ι) : Prop :=
  ∀ h, H h → test C h x

theorem soundOn (C : Rails f) (hf : IsMono f)
    {x : Bits ι} {h : ι → κ} (sep : Separates h x) :
    test C h x → f x :=
  fun witness => witness.elim fun u branch =>
    hf (x := pos h u x) (fun _ hi => hi.2)
      ((C.correct _).mp
        (C.mono (fun _ hi => hi)
          (fun _ hn hp => hn.elim (fun off => off hp.1)
            (fun other => other.elim fun _ cert =>
              cert.2.2 (sep cert.1 hp.2 cert.2.1))) branch.2))

theorem complete (C : Rails f) (h : ι → κ) {x : Bits ι} :
    f x → test C h x :=
  fun fx => ⟨occupied h x, fun _ hx => hx,
    C.mono (fun i hi => ⟨⟨i, hi, rfl⟩, hi⟩)
      (fun i absent => (Classical.em (occupied h x (h i))).elim
        (fun occ => Or.inr (occ.elim fun j cert =>
          ⟨j, cert.1, cert.2, fun eq => absent (eq ▸ cert.1)⟩)) Or.inl)
      ((C.correct x).mpr fx)⟩

theorem exactOn (C : Rails f) (hf : IsMono f)
    (H : (ι → κ) → Prop) (x : Bits ι)
    (cover : ∃ h, H h ∧ Separates h x) :
    combine C H x ↔ f x :=
  ⟨fun yes => cover.elim fun h decent =>
    soundOn C hf decent.2 (yes h decent.1), fun fx h _ => complete C h fx⟩

theorem monotone (C : Rails f) (H : (ι → κ) → Prop) : IsMono (combine C H) :=
  fun {_ _} below success h hh => (success h hh).elim fun u branch =>
    ⟨u, (fun c hc => (branch.1 c hc).elim fun i p => ⟨i, below i p.1, p.2⟩),
      C.mono (fun i p => ⟨p.1, below i p.2⟩)
        (fun _ p => p.elim Or.inl fun q =>
          Or.inr (q.elim fun j r => ⟨j, below j r.1, r.2⟩)) branch.2⟩

/-- For the sparse application, outside means that the weight exceeds k. -/
theorem simulation (C : Rails f) (hf : IsMono f)
    (H : (ι → κ) → Prop) (outside : Bits ι → Prop) (ho : IsMono outside)
    (cover : ∀ x, ¬ outside x → ∃ h, H h ∧ Separates h x) :
    IsMono (fun x => outside x ∨ combine C H x) ∧
    ∀ x, (outside x ∨ combine C H x) ↔ (outside x ∨ f x) :=
  ⟨fun {_ _} xy yes => Or.imp (ho xy) (monotone C H xy) yes, fun x =>
    ⟨fun res => (Classical.em (outside x)).elim Or.inl (fun inside =>
      Or.imp_right (exactOn C hf H x (cover x inside)).mp res),
      Or.imp_right fun fx h _ => complete C h fx⟩⟩

#print axioms simulation

end PNP.Sparse
