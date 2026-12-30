import PNP.PureWindowShort

/-!
# A common bound on all reversals of finite challenges

An apparent loss for a fixed decider budget can disappear when the
verifier fails to halt beyond the earlier window. Each such reversal
costs at least one active roster entry. This bound on reversals applies
even if the decider budget differs from one interval to the next.
-/

namespace PNP.Pure.Tape.Window

open PNP.Pure.Tape.Roster

variable {r s : Frame} {q : Nat → Nat} {a b : Nat} {v : Entry} {es : List Entry}

def active (r : Frame) (q : Nat → Nat) (b : Nat) (v : Entry) : Bool :=
  stopsBit v.machine r (b+q b)

def count (r : Frame) (q : Nat → Nat) (b : Nat) : List Entry → Nat
  | [] => 0
  | v::es => bit (active r q b v) + count r q b es

def alive (r : Frame) (q : Nat → Nat) (b : Nat) :=
  count r q b (entries r.cap)

theorem active_down (poly : Poly q) (low : a ≤ b) (yes : active r q b v = true) :
    active r q a v = true :=
  (stops_iff _ _ _).mpr fun n hn =>
    (stops_iff v.machine r _).mp yes n
      (Nat.le_trans hn (Nat.add_le_add low (lengths_increase poly low)))

theorem count_cap (r : Frame) (q : Nat → Nat) (b : Nat) (es : List Entry) :
    count r q b es ≤ es.length := by
  induction es with
  | nil => exact Nat.le_refl 0
  | cons v es ih =>
    exact Nat.le_trans (Nat.add_le_add (bit_cap _) ih)
      (Nat.le_of_eq (Nat.add_comm 1 _))

theorem count_down (r : Frame) (poly : Poly q) (low : a ≤ b) (es : List Entry) :
    count r q b es ≤ count r q a es := by
  induction es with
  | nil => exact Nat.le_refl 0
  | cons v es ih =>
    exact Nat.add_le_add (bit_le _ _ (active_down poly low)) ih

theorem count_drop (poly : Poly q) (low : a ≤ b) (mem : v ∈ es)
    (thenActive : active r q a v = true) (lost : ¬ active r q b v = true) :
    count r q b es < count r q a es := by
  induction es with
  | nil => exact nomatch mem
  | cons w es ih =>
    cases mem with
    | head =>
      have strict : bit (active r q b v) < bit (active r q a v) := by
        cases h : active r q b v with
        | true => exact (lost h).elim
        | false => exact thenActive.symm ▸ Nat.zero_lt_succ 0
      exact Nat.add_lt_add_of_lt_of_le strict (count_down r poly low es)
    | tail _ h =>
      exact Nat.add_lt_add_of_le_of_lt (bit_le _ _ (active_down poly low)) (ih h)

theorem survives (poly : Poly q) (le : a ≤ b) (stock : alive r q a ≤ alive r q b)
    (mem : v ∈ entries r.cap) (ok : active r q a v = true) : active r q b v = true := by
  cases h : active r q b v with
  | true => rfl
  | false => exact (Nat.not_le_of_lt
      (count_drop poly le mem ok (fun yes => Bool.noConfusion (h.symm.trans yes))) stock).elim

theorem holds_later (poly : Poly q) (le : a ≤ b) (stock : alive r q a ≤ alive r q b)
    (hit : failsAt r q s a = true) : failsAt r q s b = true := by
  obtain ⟨F,fit,hard⟩ := (fails_iff _ _ _ _).mp hit
  obtain ⟨v,mem,stop,agree⟩ := fit.entry
  have ok := survives poly le stock mem ((stops_iff _ _ _).mpr stop)
  exact (fails_iff _ _ _ _).mpr
    ⟨shownBy v r q,shownBy_fit mem ((stops_iff _ _ _).mp ok),
     fun easy => hard ((easy.restrict le).transfer agree)⟩

theorem reversal_cost (poly : Poly q) (le : a ≤ b) (hit : failsAt r q s a = true)
    (lost : failsAt r q s b = false) : alive r q b < alive r q a :=
  Nat.lt_of_not_ge fun ge => Bool.noConfusion (lost.symm.trans (holds_later poly le ge hit))

inductive Reversals (r : Frame) (q : Nat → Nat) : Nat → Nat → Nat → Prop where
  | init (a : Nat) : Reversals r q a a 0
  | step {a b c d t : Nat} {s : Frame} :
      Reversals r q a b t → b ≤ c → c ≤ d →
      failsAt r q s c = true → failsAt r q s d = false → Reversals r q a d (t+1)

theorem paid {t : Nat} (poly : Poly q) (h : Reversals r q a b t) :
    alive r q b + t ≤ alive r q a := by
  induction h with
  | init => exact Nat.le_refl _
  | @step b c d t s _ bc cd hit lost ih =>
    have dec := Nat.le_trans (reversal_cost poly cd hit lost) (count_down r poly bc _)
    exact Nat.le_trans (Nat.le_of_eq (Nat.succ_add _ _).symm)
      (Nat.le_trans (Nat.add_le_add_right dec t) ih)

theorem finite_reversals {t : Nat} (poly : Poly q) (h : Reversals r q a b t) :
    t ≤ (entries r.cap).length :=
  Nat.le_trans (Nat.le_add_left t _) (Nat.le_trans (paid poly h) (count_cap r q a _))

theorem nonincrease (r : Frame) (poly : Poly q) (le : a ≤ b) :
    alive r q b ≤ alive r q a := count_down r poly le _

end PNP.Pure.Tape.Window

#print axioms PNP.Pure.Tape.Window.active_down
#print axioms PNP.Pure.Tape.Window.count_cap
#print axioms PNP.Pure.Tape.Window.count_down
#print axioms PNP.Pure.Tape.Window.count_drop
#print axioms PNP.Pure.Tape.Window.survives
#print axioms PNP.Pure.Tape.Window.holds_later
#print axioms PNP.Pure.Tape.Window.reversal_cost
#print axioms PNP.Pure.Tape.Window.paid
#print axioms PNP.Pure.Tape.Window.finite_reversals
#print axioms PNP.Pure.Tape.Window.nonincrease
