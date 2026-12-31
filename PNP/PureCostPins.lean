import PNP.PureCostData

/-!
# Repeating the input on six lanes preserves circuit size

An n-bit input is repeated on the six lanes. The extra endpoint of
every lane is fixed to false. A program on the ordinary n inputs can
read the first lane. Conversely, wires from all six lanes can be
identified, using a single free constant for the endpoint.
-/

namespace PNP.Pure.Tape.Peak.Cert

open TraceBound Universal Lift

variable {n : Nat}

def fan (x : Word n) : Input (Pin n) := fun p => stream x p.2.val

def firstPin (i : Fin n) : Pin n :=
  (⟨0, Nat.zero_lt_succ 5⟩, ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

def fromInput (p : Pin n) : Option (Fin n) :=
  if h : p.2.val < n then some ⟨p.2.val, h⟩ else none

def onPins (p : Program (Fin n)) : Program (Pin n) := reindex p firstPin

def onWord (p : Program (Pin n)) : Program (Fin n) :=
  .const false (reindex p fromInput)

theorem pins_size (p : Program (Fin n)) : (onPins p).size = p.size :=
  reindex_size p firstPin

theorem word_size (p : Program (Pin n)) : (onWord p).size = p.size :=
  reindex_size p fromInput

theorem pins_negs (p : Program (Fin n)) : (onPins p).negs = p.negs :=
  reindex_negs p firstPin

theorem word_negs (p : Program (Pin n)) : (onWord p).negs = p.negs :=
  reindex_negs p fromInput

theorem pins_output (p : Program (Fin n)) (x : Word n) : output (onPins p) (fan x) = output p x :=
  reindex_eval p firstPin x (fan x) (fun i => in_word x i.isLt)

theorem from_input (x : Word n) (j : Pin n) : extend x false (fromInput j) = fan x j := by
  unfold fromInput
  by_cases h : j.2.val < n
  · rw [dite_eq_left h]
    exact (in_word x h).symm
  · rw [dite_eq_right h]
    exact (show stream x j.2.val = false from dite_eq_right h).symm

theorem word_output (p : Program (Pin n)) (x : Word n) : output (onWord p) x = output p (fan x) :=
  reindex_eval p fromInput (fan x) (extend x false) (from_input x)

theorem fits_pins {s : Nat} {v : Bits} : Fits n v s ↔
    ∃ p : Program (Pin n), p.size ≤ s ∧ ∀ x : Word n, output p (fan x) = v (value x) := by
  constructor
  · rintro ⟨p, bound, eq⟩
    exact ⟨onPins p, Nat.le_trans (Nat.le_of_eq (pins_size p)) bound,
      fun x => (pins_output p x).trans (eq x)⟩
  · rintro ⟨p, bound, eq⟩
    exact ⟨onWord p, Nat.le_trans (Nat.le_of_eq (word_size p)) bound,
      fun x => (word_output p x).trans (eq x)⟩

end PNP.Pure.Tape.Peak.Cert

#print axioms PNP.Pure.Tape.Peak.Cert.pins_size
#print axioms PNP.Pure.Tape.Peak.Cert.word_size
#print axioms PNP.Pure.Tape.Peak.Cert.pins_negs
#print axioms PNP.Pure.Tape.Peak.Cert.word_negs
#print axioms PNP.Pure.Tape.Peak.Cert.pins_output
#print axioms PNP.Pure.Tape.Peak.Cert.from_input
#print axioms PNP.Pure.Tape.Peak.Cert.word_output
#print axioms PNP.Pure.Tape.Peak.Cert.fits_pins
