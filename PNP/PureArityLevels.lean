import PNP.PureArityOptimum

/-!
# Ordered levels for the inversion bound

For a pair of predicates U and V at each level, V implies U, and
entering a higher U implies all lower V. A level contributes a yes
exactly on U without V. The final V is always false. Splitting these
levels into two equal groups costs one inversion of the middle V.
-/

namespace PNP.Pure.Arity

variable {W X : Type} {e : X → Input W} {f g : X → Prop} {s : X → Bool}
variable {U : Nat → X → Prop} {b i j : Nat}

def OnPins (e : X → Input W) (p : Program W) (f : X → Prop) :=
  ∀ x, f x ↔ output p (e x) = true

def Positive (e : X → Input W) (f : X → Prop) :=
  ∃ p, p.negs = 0 ∧ OnPins e p f

theorem positive_lift (h : Positive e f) (s : X → Bool) :
    Positive (supply e s) f :=
  h.elim fun p hp => ⟨reindex p some, (reindex_negs _ _).trans hp.1, fun x =>
    (hp.2 x).trans (bit_congr (reindex_eval p some (e x) (supply e s x)
      (fun _ => rfl))).symm⟩

theorem positive_gate (op : Bin) (hf : Positive e f) (hg : Positive e g) :
    Positive e (fun x => match op with
      | .both => f x ∧ g x
      | .either => f x ∨ g x) :=
  hf.elim fun p hp => hg.elim fun q hq =>
    ⟨joint op p q, (joint_negs _ _ _).trans (add_eq hq.1 hp.1), fun x =>
      Iff.trans (show _ ↔ combine op (output p (e x)) (output q (e x)) = true from
        match op with
        | .both =>
          Iff.trans ⟨And.imp (hp.2 x).mp (hq.2 x).mp, And.imp (hp.2 x).mpr (hq.2 x).mpr⟩
            (and_bit _ _)
        | .either =>
          Iff.trans ⟨Or.imp (hp.2 x).mp (hq.2 x).mp, Or.imp (hp.2 x).mpr (hq.2 x).mpr⟩
            (or_bit _ _))
        (bit_congr (joint_eval _ _ _ _)).symm⟩

theorem middle_bit (h : Positive e f) :
    ∃ p : Program W, p.negs = 1 ∧ OnPins e p (fun x => ¬f x) :=
  h.elim fun test ht =>
    let last : Program (Option W) := .inv none (.output none)
    have flip : ∀ y : Bool, ¬y = true ↔ (!y) = true := fun
      | true => ⟨fun h => False.elim (h rfl), fun h => nomatch h⟩
      | false => ⟨fun _ => rfl, fun _ h => nomatch h⟩
    ⟨stitch test last, (stitch_negs _ _).trans (add_eq rfl ht.1), fun x =>
      Iff.trans ⟨fun h hit => h ((ht.2 x).mpr hit), fun h hit => h ((ht.2 x).mp hit)⟩ <|
        (flip _).trans (bit_congr (stitch_eval test last (e x))).symm⟩

def selected (b : Nat) (s : X → Bool) (x : X) (i : Nat) :=
  if s x then i else b+i

theorem select_positive (low : Positive e (U i)) (high : Positive e (U (b+i)))
    (exclusive : ∀ x, s x = true → ¬U (b+i) x) :
    Positive (supply e s) (fun x => U (selected b s x i) x) :=
  have pin : Positive (supply e s) (fun x => s x = true) :=
    ⟨.output none, rfl, fun _ => Iff.rfl⟩
  have mix := positive_gate .either (positive_gate .both pin (positive_lift low s))
    (positive_lift high s)
  mix.elim fun p hp =>
    ⟨p, hp.1, fun x =>
      Iff.trans (if h : s x = true then
        have eq : selected b s x i = i := ite_eq_left h
        ⟨fun yes => .inl ⟨h, eq ▸ yes⟩, fun yes =>
          yes.elim (fun first => Eq.subst (motive := fun k => U k x) eq.symm first.2)
            (fun bad => False.elim (exclusive x h bad))⟩
      else
        have eq : selected b s x i = b+i := ite_eq_right h
        ⟨fun yes => .inr (eq ▸ yes), fun yes =>
          yes.elim (fun bad => False.elim (h bad.1))
            (fun last => Eq.subst (motive := fun k => U k x) eq.symm last)⟩) (hp.2 x)⟩

def Levels (e : X → Input W) (b : Nat) (U V : Nat → X → Prop) :=
  (∀ i, i < b → Positive e (U i) ∧ Positive e (V i)) ∧
  (∀ i, i < b → ∀ x, V i x → U i x) ∧
  (∀ i j, i < j → j < b → ∀ x, U j x → V i x) ∧
  ∀ i, i+1 = b → ∀ x, ¬V i x

def Between (b : Nat) (U V : Nat → X → Prop) (x : X) :=
  ∃ i, i < b ∧ U i x ∧ ¬V i x

def folded (b : Nat) (s : X → Bool) (U : Nat → X → Prop) (i : Nat) (x : X) :=
  U (selected b s x i) x

theorem selected_lt (s : X → Bool) (x : X) (lt : i < b) :
    selected b s x i < b+b :=
  if h : s x = true then
    have eq : selected b s x i = i := ite_eq_left h
    Nat.lt_of_le_of_lt (Nat.le_of_eq eq) (Nat.lt_of_lt_of_le lt (Nat.le_add_right _ _))
  else
    have eq : selected b s x i = b+i := ite_eq_right h
    Nat.lt_of_le_of_lt (Nat.le_of_eq eq) (Nat.add_lt_add_left lt _)

theorem selected_strict (b : Nat) (s : X → Bool) (x : X) (lt : i < j) :
    selected b s x i < selected b s x j :=
  if h : s x = true then
    have first : selected b s x i = i := ite_eq_left h
    have second : selected b s x j = j := ite_eq_left h
    Nat.lt_of_lt_of_eq (Nat.lt_of_le_of_lt (Nat.le_of_eq first) lt) second.symm
  else
    have first : selected b s x i = b+i := ite_eq_right h
    have second : selected b s x j = b+j := ite_eq_right h
    Nat.lt_of_lt_of_eq
      (Nat.lt_of_le_of_lt (Nat.le_of_eq first) (Nat.add_lt_add_left lt b)) second.symm

end PNP.Pure.Arity

#print axioms PNP.Pure.Arity.positive_lift
#print axioms PNP.Pure.Arity.positive_gate
#print axioms PNP.Pure.Arity.middle_bit
#print axioms PNP.Pure.Arity.select_positive
#print axioms PNP.Pure.Arity.selected_lt
#print axioms PNP.Pure.Arity.selected_strict
