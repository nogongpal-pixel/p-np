import PNP.PurePath

/-!
# Sharing intermediate values

A representation is required to be correct on an arbitrary family of
environments. It need not be correct away from that family. The family
can in particular be an exact weight layer.

A binding exposes a computed Boolean on a fresh input wire to a second
program. All previous realizations are available at their previous cost.
-/

namespace PNP.Pure

variable {W V X : Type} {k b a : Nat}

theorem bool_agree {p q : Bool} (h : p = true ↔ q = true) : p = q :=
  match p, q with
  | true, _ => (h.mp rfl).symm
  | false, true => nomatch h.mpr rfl
  | false, false => rfl

theorem Test.witness {P : Input W → Prop} (h : Test k P) :
    ∃ g : Input W → Bool, ∀ x, P x ↔ g x = true := by
  induction h with
  | pin i => exact ⟨fun x => x i, fun _ => Iff.rfl⟩
  | lit b => exact ⟨fun _ => b, fun _ => Iff.rfl⟩
  | both _ _ ih ih' =>
    exact ih.elim fun g hg => ih'.elim fun f hf =>
      ⟨fun x => g x && f x, fun x =>
        (Iff.intro (And.imp (hg x).mp (hf x).mp)
          (And.imp (hg x).mpr (hf x).mpr)).trans (and_bit _ _)⟩
  | either _ _ ih ih' =>
    exact ih.elim fun g hg => ih'.elim fun f hf =>
      ⟨fun x => g x || f x, fun x =>
        (Iff.intro (Or.imp (hg x).mp (hf x).mp)
          (Or.imp (hg x).mpr (hf x).mpr)).trans (or_bit _ _)⟩
  | @bind W g _ _ _ _ _ _ ih =>
    exact ih.elim fun f hf =>
      ⟨fun x => f (extend x (g x)), fun x => hf _⟩
  | agree _ eq ih =>
    exact ih.elim fun g hg => ⟨g, fun x => (eq x).symm.trans (hg x)⟩

def forget (x : Input (Option W)) : Input W := fun i => x (some i)

theorem Test.rename {P : Input W → Prop} (h : Test k P) (r : W → V) :
    Test k (fun x => P (fun i => x (r i))) := by
  induction h generalizing V with
  | pin i => exact .pin (r i)
  | lit b => exact .lit b
  | both _ _ ih ih' => exact .both (ih r) (ih' r)
  | either _ _ ih ih' => exact .either (ih r) (ih' r)
  | agree _ eq ih => exact (ih r).agree fun _ => eq _
  | @bind W g H a b hG hH ih ih' =>
    exact (Test.bind (g := fun x => g (fun i => x (r i))) (ih r)
      (ih' (Option.map r))).agree fun _ =>
      ⟨hH.increasing (fun | none => id | some _ => id),
       hH.increasing (fun | none => id | some _ => id)⟩

def more (r : Input V → Input W) (x : Input (Option V)) : Input (Option W) :=
  extend (r (forget x)) (x none)

theorem Test.rewire {P : Input W → Prop} (h : Test k P)
    (r : Input V → Input W) (free : ∀ i, Test 0 (fun x => r x i = true)) :
    Test k (fun x => P (r x)) := by
  induction h generalizing V with
  | pin i => exact free i
  | lit b => exact .lit b
  | both _ _ ih ih' => exact .both (ih r free) (ih' r free)
  | either _ _ ih ih' => exact .either (ih r free) (ih' r free)
  | agree _ eq ih => exact (ih r free).agree fun _ => eq _
  | @bind W g H a b _ _ ih ih' =>
    exact Test.bind (g := fun x => g (r x)) (ih r free)
      (ih' (more r) (fun | none => .pin none | some i => (free i).rename some))

theorem Fits.weaken {g : Input W → Bool} (h : Fits k g) (le : k ≤ b) : Fits b g :=
  h.elim fun a ha => ⟨a, Nat.le_trans ha.1 le, ha.2⟩

def Real (e : X → Input W) (g : X → Bool) (k : Nat) :=
  ∃ f, Fits k f ∧ ∀ x, f (e x) = g x

def supply (e : X → Input W) (g : X → Bool) (x : X) : Input (Option W) :=
  extend (e x) (g x)

variable {e : X → Input W} {u v : X → Bool}

theorem Real.weaken (h : Real e u a) (le : a ≤ k) : Real e u k :=
  h.elim fun f hf => ⟨f, hf.1.weaken le, hf.2⟩

theorem Real.agree (h : Real e u a) (eq : ∀ x, u x = v x) : Real e v a :=
  h.elim fun f hf => ⟨f, hf.1, fun x => (hf.2 x).trans (eq x)⟩

theorem Real.ofTest {P : Input W → Prop} (h : Test a P) (le : a ≤ k)
    (eq : ∀ x, P (e x) ↔ u x = true) : Real e u k :=
  h.witness.elim fun f hf =>
    ⟨f, ⟨a, le, h.agree hf⟩, fun x => bool_agree ((hf _).symm.trans (eq x))⟩

theorem Real.lift (h : Real e u a) (v : X → Bool) : Real (supply e v) u a :=
  h.elim fun f hf => hf.1.elim fun c hc =>
    ⟨fun x => f (forget x), ⟨c, hc.1, hc.2.rename some⟩, hf.2⟩

theorem Real.pin (e : X → Input W) (i : W) : Real e (fun x => e x i) k :=
  ⟨fun x => x i, ⟨0, Nat.zero_le _, .pin i⟩, fun _ => rfl⟩

theorem Real.lit (e : X → Input W) (c : Bool) : Real e (fun _ => c) k :=
  ⟨fun _ => c, ⟨0, Nat.zero_le _, .lit c⟩, fun _ => rfl⟩

theorem Real.bind (h : Real e u a) (next : Real (supply e u) v b) :
    Real e v (b+a) :=
  h.elim fun f hf => next.elim fun g hg =>
  hf.1.elim fun i hi => hg.1.elim fun j hj =>
    ⟨fun x => g (extend x (f x)),
      ⟨j+i, Nat.add_le_add hj.1 hi.1, .bind (g := f) hi.2 hj.2⟩, fun x =>
        (congrArg (fun z => g (extend (e x) z)) (hf.2 x)).trans (hg.2 x)⟩

theorem Real.gate (op : Bin) (hu : Real e u a) (hv : Real e v b) :
    Real e (fun x => combine op (u x) (v x)) (a+b+1) :=
  hu.elim fun f hf => hv.elim fun g hg =>
  hf.1.elim fun i hi => hg.1.elim fun j hj =>
    have test : Test (i+j+1) (fun x => combine op (f x) (g x) = true) :=
      match op with
      | .both => (Test.both hi.2 hj.2).agree fun _ => and_bit _ _
      | .either => (Test.either hi.2 hj.2).agree fun _ => or_bit _ _
    ⟨_, ⟨_, Nat.succ_le_succ (Nat.add_le_add hi.1 hj.1), test⟩,
      fun x => congr (congrArg (combine op) (hf.2 x)) (hg.2 x)⟩

theorem Real.fits {g : Input W → Bool} (h : Real (fun x => x) g k) : Fits k g :=
  h.elim fun _ hf => hf.1.elim fun _ hi =>
    ⟨_, hi.1, hi.2.agree fun x =>
      ⟨fun yes => (hf.2 x).symm.trans yes, fun yes => (hf.2 x).trans yes⟩⟩

theorem Fits.real {g : Input W → Bool} (h : Fits k g) : Real (fun x => x) g k :=
  ⟨g, h, fun _ => rfl⟩

def Lifts (e : X → Input W) (e' : X → Input V) :=
  ∀ {g : X → Bool} {c : Nat}, Real e g c → Real e' g c

theorem Lifts.keep {e' : X → Input V} (h : Lifts e e') (g : X → Bool) :
    Lifts e (supply e' g) := fun r => (h r).lift g

/-- Provide every signal in a finite list, once each, at cost at most k per signal. -/
theorem Real.list {I : Type} (l : List I) (g : I → X → Bool)
    (each : ∀ i ∈ l, Real e (g i) k)
    (use : ∀ {V : Type} (e' : X → Input V), Lifts e e' →
      (∀ i ∈ l, Real e' (g i) 0) → Real e' u b) :
    Real e u (b + k*l.length) := by
  induction l generalizing W with
  | nil => exact use e (fun r => r) (fun _ h => nomatch h)
  | cons i l ih =>
    have tail : Real (supply e (g i)) u (b + k*l.length) :=
      ih (fun j hj => (each j (.tail i hj)).lift _)
        (fun e' hfree provided =>
          use e' (fun r => hfree (r.lift _)) (fun j hj =>
            match hj with
            | .head _ => hfree (Real.pin _ none)
            | .tail _ mem => provided j mem))
    exact ((each i (.head _)).bind tail).weaken (Nat.le_of_eq (Nat.add_assoc b _ k))

end PNP.Pure

#print axioms PNP.Pure.Test.rewire
#print axioms PNP.Pure.Real.bind
#print axioms PNP.Pure.Real.list
