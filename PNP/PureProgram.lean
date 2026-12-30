import PNP.PureCompiler

/-!
# Ordinary shared computations on Boolean signals

The environment e records which signals are available as free inputs.
Unlike Real, this relation permits negations.
-/

namespace PNP.Pure

variable {W V X : Type} {s t k : Nat}

def Run (e : X → Input W) (u : X → Bool) (k : Nat) :=
  ∃ p : Program W, p.size ≤ k ∧ ∀ x, output p (e x) = u x

variable {e : X → Input W} {u v : X → Bool}

theorem Run.pin (e : X → Input W) (i : W) : Run e (fun x => e x i) k :=
  ⟨.output i, Nat.zero_le _, fun _ => rfl⟩

theorem Run.lit (e : X → Input W) (b : Bool) : Run e (fun _ => b) k :=
  ⟨.const b (.output none), Nat.zero_le _, fun _ => rfl⟩

theorem Run.weaken (h : Run e u k) (le : k ≤ s) : Run e u s :=
  h.elim fun p hp => ⟨p, Nat.le_trans hp.1 le, hp.2⟩

theorem Run.agree (h : Run e u k) (eq : ∀ x, u x = v x) : Run e v k :=
  h.elim fun p hp => ⟨p, hp.1, fun x => (hp.2 x).trans (eq x)⟩

theorem Run.rename (h : Run e u k) (e' : X → Input V)
    (r : W → V) (same : ∀ x i, e' x (r i) = e x i) : Run e' u k :=
  h.elim fun p hp => ⟨reindex p r, Nat.le_trans (Nat.le_of_eq (reindex_size _ _)) hp.1,
    fun x => (reindex_eval _ _ _ _ (same x)).trans (hp.2 x)⟩

theorem Run.lift (h : Run e u k) (v : X → Bool) : Run (supply e v) u k :=
  h.rename _ some fun _ _ => rfl

theorem Run.gate (op : Bin) (hu : Run e u s) (hv : Run e v t) :
    Run e (fun x => combine op (u x) (v x)) (s+t+1) :=
  hu.elim fun p hp => hv.elim fun q hq =>
    ⟨joint op p q, Nat.le_trans (Nat.le_of_eq (joint_size _ _ _))
      (Nat.succ_le_succ (Nat.add_le_add hp.1 hq.1)),
      fun x => (joint_eval _ _ _ _).trans (congr (congrArg (combine op) (hp.2 x)) (hq.2 x))⟩

theorem Run.bind (hu : Run e u s) (next : Run (supply e u) v t) : Run e v (t+s) :=
  hu.elim fun p hp => next.elim fun q hq =>
    ⟨stitch p q, Nat.le_trans (Nat.le_of_eq (stitch_size _ _)) (Nat.add_le_add hq.1 hp.1),
      fun x => (stitch_eval p q _).trans
        ((congrArg (fun b => output q (extend (e x) b)) (hp.2 x)).trans (hq.2 x))⟩

theorem Run.negate (h : Run e u s) : Run e (fun x => !(u x)) (s+1) :=
  (h.bind (t := 1) ⟨.inv none (.output none), Nat.le_refl _, fun _ => rfl⟩).weaken
    (Nat.le_of_eq (Nat.add_comm 1 s))

theorem Run.real (h : Real e u s) : Run e u s :=
  h.elim fun _ hu => hu.1.elim fun _ cost => cost.2.compile.elim fun p hp =>
    ⟨p, Nat.le_trans (Nat.le_of_eq hp.1) cost.1, fun x =>
      (bool_agree (hp.2.2 _).symm).trans (hu.2 x)⟩

def Keeps (e : X → Input W) (e' : X → Input V) :=
  ∀ {g : X → Bool} {c : Nat}, Run e g c → Run e' g c

theorem Run.list {I : Type} (l : List I) (g : I → X → Bool)
    (each : ∀ i ∈ l, Run e (g i) k)
    (use : ∀ {V : Type} (e' : X → Input V), Keeps e e' →
      (∀ i ∈ l, Run e' (g i) 0) → Run e' u t) :
    Run e u (t + k*l.length) := by
  induction l generalizing W with
  | nil => exact use e (fun r => r) (fun _ h => nomatch h)
  | cons i l ih =>
    have tail : Run (supply e (g i)) u (t + k*l.length) :=
      ih (fun j hj => (each j (.tail i hj)).lift _)
        (fun e' keep provided =>
          use e' (fun r => keep (r.lift _)) (fun j hj =>
            match hj with
            | .head _ => keep (Run.pin _ none)
            | .tail _ mem => provided j mem))
    exact ((each i (.head _)).bind tail).weaken (Nat.le_of_eq (Nat.add_assoc t _ k))

variable {I : Type}

def any (p : I → Bool) : List I → Bool
  | [] => false
  | i :: l => any p l || p i

theorem any_iff (p : I → Bool) (l : List I) :
    any p l = true ↔ ∃ i ∈ l, p i = true := by
  induction l with
  | nil =>
    exact ⟨fun h => (nomatch h), fun h => h.elim fun _ hx => nomatch hx.1⟩
  | cons i l ih =>
    exact ⟨fun yes => ((or_bit _ _).mpr yes).elim
      (fun earlier => (ih.mp earlier).elim fun j hj => ⟨j, .tail i hj.1, hj.2⟩)
      (fun hit => ⟨i, .head _, hit⟩), fun h => h.elim fun j hj =>
        (or_bit _ _).mp (match hj.1 with
          | .head _ => .inr hj.2
          | .tail _ mem => .inl (ih.mpr ⟨j, mem, hj.2⟩))⟩

theorem Run.any (l : List I) (p : I → X → Bool) (each : ∀ i ∈ l, Run e (p i) k) :
    Run e (fun x => Pure.any (fun i => p i x) l) ((k+1)*l.length) := by
  induction l with
  | nil => exact .lit e false
  | cons i l ih =>
    exact Run.gate .either (ih fun j mem => each j (.tail i mem)) (each i (.head _))

end PNP.Pure

#print axioms PNP.Pure.Run.bind
#print axioms PNP.Pure.Run.list
#print axioms PNP.Pure.Run.any
