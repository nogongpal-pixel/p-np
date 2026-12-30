import PNP.PureArity

/-!
# Preferences for individual pins

A preferred bit can replace the current value without losing acceptance.
It suffices to check such a change on the pins that determine the output.
Combining two wires preserves a common preference, and inversion reverses
a preference. No efficiency assertion about finding preferences is made.
-/

namespace PNP.Pure.Arity

open Tape Hostile

variable {W : Type} {p : Program W} {l : List W} {u : Input W}

def Favors (p : Program W) (u : Input W) :=
  ∀ x y : Input W, (∀ i, x i = u i → y i = u i) →
    output p x = true → output p y = true

def Preferred (p : Program W) := ∃ u, Favors p u

def Short (p : Program W) :=
  ∃ l, l.length + p.negs ≤ p.size ∧ Determines p l

theorem local_preference (wins : Favors p u) (fixed : Determines p l)
    (x y : Input W) (rel : ∀ i ∈ l, x i = u i → y i = u i) :
    output p x = true → output p y = true :=
  let z := fun i => if x i = u i then x i else y i
  have step : ∀ i, x i = u i → z i = u i :=
    fun _ eq => (ite_eq_left eq).trans eq
  have agree : ∀ i ∈ l, z i = y i := fun i hi =>
    if h : x i = u i then (ite_eq_left h).trans (h.trans (rel i hi h).symm)
    else ite_eq_right h
  fun yes => (fixed z y agree).symm.trans (wins x z step yes)

theorem increasing_binary (op : Bin) {a b c d : Bool}
    (left : a = true → b = true) (right : c = true → d = true) :
    combine op a c = true → combine op b d = true :=
  match op with
  | .both => fun h => (and_bit _ _).mp <| And.imp left right ((and_bit _ _).mpr h)
  | .either => fun h => (or_bit _ _).mp <| Or.imp left right ((or_bit _ _).mpr h)

theorem dual_true (b : Bool) : (!b) = true ↔ b = false :=
  match b with
  | true => ⟨fun h => (nomatch h), fun h => nomatch h⟩
  | false => ⟨fun _ => rfl, fun _ => rfl⟩

theorem favor_binary (op : Bin) (v : Bool) {a b c d : Bool}
    (left : a = v → b = v) (right : c = v → d = v) :
    combine op a c = v → combine op b d = v :=
  match v with
  | true => increasing_binary op left right
  | false =>
    have first : (!a) = true → (!b) = true :=
      fun h => (dual_true _).mpr (left ((dual_true _).mp h))
    have last : (!c) = true → (!d) = true :=
      fun h => (dual_true _).mpr (right ((dual_true _).mp h))
    fun h => (dual_true _).mp <| (deMorgan op b d).symm.trans <|
      increasing_binary (dual op) first last ((deMorgan op a c).trans ((dual_true _).mpr h))

theorem favor_inversion (v : Bool) {a b : Bool}
    (h : a = (!v) → b = (!v)) (eq : (!a) = v) : (!b) = v :=
  have known : a = (!v) := (involution a).trans (congrArg Bool.not eq)
  (congrArg Bool.not (h known)).trans (involution v).symm

theorem favor_const {r : Program (Option W)} (b : Bool) (h : Preferred r) :
    Preferred (.const b r) :=
  h.elim fun v hv =>
    ⟨fun i => v (some i), fun x y step => hv (extend x b) (extend y b) fun
      | none => id
      | some i => step i⟩

variable [DecidableEq W]

variable {r : Program (Option W)} {pins : List (Option W)} {i j : W}

theorem favor_gate (op : Bin) (hi : i ∉ oldPins pins) (hj : j ∉ oldPins pins)
    (fixed : Determines r pins) (best : Preferred r) :
    Preferred (.gate op i j r) :=
  best.elim fun v hv =>
    let w := fun a => if a = i then v none else if a = j then v none else v (some a)
    have first : w i = v none := ite_eq_left rfl
    have second : w j = v none :=
      if eq : j = i then ite_eq_left eq else (ite_eq_right eq).trans (ite_eq_left rfl)
    have old : ∀ a ∈ oldPins pins, w a = v (some a) :=
      fun a ha =>
        have ne : a ≠ i := fun eq => hi (eq ▸ ha)
        have diff : a ≠ j := fun eq => hj (eq ▸ ha)
        (ite_eq_right ne).trans (ite_eq_right diff)
    ⟨w, fun x y step =>
      have aligned : ∀ a b, w a = b → x a = b → y a = b :=
        fun a _ eq h => (step a (h.trans eq.symm)).trans eq
      local_preference hv fixed (extend x (combine op (x i) (x j)))
        (extend y (combine op (y i) (y j))) fun
        | none, _ => favor_binary op (v none) (aligned i _ first) (aligned j _ second)
        | some a, mem => aligned a _ (old a (retain pins a mem))⟩

theorem favor_inv (hi : i ∉ oldPins pins) (fixed : Determines r pins)
    (best : Preferred r) : Preferred (.inv i r) :=
  best.elim fun v hv =>
    let w := fun a => if a = i then !(v none) else v (some a)
    have at_i : w i = !(v none) := ite_eq_left rfl
    have old : ∀ a ∈ oldPins pins, w a = v (some a) :=
      fun a ha => ite_eq_right (show a ≠ i from fun eq => hi (eq ▸ ha))
    ⟨w, fun x y step =>
      have aligned : ∀ a b, w a = b → x a = b → y a = b :=
        fun a _ eq h => (step a (h.trans eq.symm)).trans eq
      local_preference hv fixed (extend x (!x i)) (extend y (!y i)) fun
        | none, _ => favor_inversion (v none) (aligned i _ at_i)
        | some a, mem => aligned a _ (old a (retain pins a mem))⟩

omit [DecidableEq W] in
theorem unused_inv (i : W) (absent : none ∉ pins)
    (fixed : Determines r pins) (best : Preferred r) : Preferred (.inv i r) :=
  best.elim fun v hv =>
    ⟨fun a => v (some a), fun x y step =>
      local_preference hv fixed (extend x (!x i)) (extend y (!y i)) fun
        | none, mem => False.elim (absent mem)
        | some a, _ => step a⟩

end PNP.Pure.Arity

#print axioms PNP.Pure.Arity.local_preference
#print axioms PNP.Pure.Arity.increasing_binary
#print axioms PNP.Pure.Arity.dual_true
#print axioms PNP.Pure.Arity.favor_binary
#print axioms PNP.Pure.Arity.favor_inversion
#print axioms PNP.Pure.Arity.favor_const
#print axioms PNP.Pure.Arity.favor_gate
#print axioms PNP.Pure.Arity.favor_inv
#print axioms PNP.Pure.Arity.unused_inv
