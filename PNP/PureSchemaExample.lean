import PNP.PureSchemaCheck

/-!
# A three-bit main word distinguished by the layout restriction

Take 110 as main word. The original test can use a flagged position
inside the certificate. No machine description is assumed here.
The only two true bits of this certificate mark the initial head
and supply that delimiter. Coordinates are kept as radix expressions.
-/

namespace PNP.Pure.Tape.Universal.Strict

def main : Word 3 := unary 2

def headPos := place 3 2 0 0 0 0 0

def signal := certSize 2 + 2

def light (i : Nat) : Bool :=
  if i = headPos then true else if i = signal then true else false

def exampleCert : Word (certSize 3) := fun j => light j.val

def full : Word (3 + certSize 3) := append main exampleCert

def exampleData := data full 3 2

theorem signal_digits : signal = place 3 1 1 2 3 1 0 := rfl

theorem example_read {i : Nat} (h : i < certSize 3) : Lift.stream full (3+i) = light i :=
  (Lift.stream_right main exampleCert h).trans (Lift.in_word exampleCert h)

theorem light_false {i : Nat} (a : i ≠ headPos) (b : i ≠ signal) : light i = false := by
  unfold light
  rw [ite_eq_right a, ite_eq_right b]

theorem signal_on : light signal = true := by
  unfold light
  cases Nat.decEq signal headPos with
  | isTrue h => exact ite_eq_left h
  | isFalse h => rw [ite_eq_right h, ite_eq_left rfl]

theorem example_header : HeaderOK full 2 := by
  constructor
  · exact (Lift.stream_left main exampleCert (Nat.lt_succ_self 2)).trans
      ((Lift.in_word main (Nat.lt_succ_self 2)).trans
        (Bool.eq_false_iff.mpr fun h => Nat.lt_irrefl 2 ((truth _).mp h)))
  · intro i hi
    have low := Nat.lt_succ_of_lt hi
    exact (Lift.stream_left main exampleCert low).trans
      ((Lift.in_word main low).trans ((truth _).mpr hi))

theorem example_gap : GapOK full 2 0 :=
  ⟨(example_read (i := signal) (by decide)).trans signal_on,
    fun _ h => (Nat.not_lt_zero _ h).elim⟩

theorem example_shape : Universal.Shape full 3 2 0 :=
  ⟨rfl, Nat.le_refl _, Nat.le_succ _, Nat.zero_le _, example_header, example_gap⟩

theorem example_head : exampleData.head 0 0 := by
  have entry : ∀ {k : Nat} (w : Word k),
      Lift.stream w (3+headPos) = true → (data w 3 2).head 0 0 :=
    fun _ h => h
  have lit : light headPos = true := ite_eq_left (show headPos = headPos from rfl)
  exact entry full ((example_read (i := headPos) (by decide)).trans lit)

theorem no_example_flag {t q : Nat} (ht : t < 2) (hq : q ≤ 2) :
    ¬exampleData.flag t q := by
  have small : place 2 t q 0 0 0 0 < place 2 2 0 0 0 0 0 :=
    put_below (put_below (put_below (put_below (put_below ht hq)
      (Nat.zero_le _)) (Nat.zero_le _)) (Nat.zero_le _)) (Nat.zero_le _)
  have lt := Nat.lt_trans small (show place 2 2 0 0 0 0 0 < certSize 3 by decide)
  have left := Nat.lt_trans small (show place 2 2 0 0 0 0 0 < headPos by decide)
  have right := Nat.lt_trans small (show place 2 2 0 0 0 0 0 < signal by decide)
  exact Bool.eq_false_iff.mp ((example_read lt).trans
    (light_false (Nat.ne_of_lt left) (Nat.ne_of_lt right)))

def probe : TableBit := fun t _ _ _ b _ => if t = 2 then true else if b = 1 then true else false

theorem probe_head : readTable 3 probe headPos = true :=
  table_at 3 probe 2 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)

theorem probe_signal : readTable 3 probe signal = true := by
  rw [signal_digits]
  exact table_at 3 probe 1 (by decide : 1 ≤ 3) (by decide : 2 ≤ 3)
    (Nat.le_refl 3) (by decide : 1 ≤ 3) (Nat.zero_le _)

theorem unmarked {i : Nat} (hi : i < certSize 3) (miss : readTable 3 probe i = false) :
    Lift.stream full (3+i) ≠ true := by
  have ne : ∀ j, readTable 3 probe j = true → i ≠ j :=
    fun j hit eq => Bool.false_ne_true
      (miss.symm.trans ((congrArg (readTable 3 probe) eq).trans hit))
  exact Bool.eq_false_iff.mp ((example_read hi).trans
    (light_false (ne _ probe_head) (ne _ probe_signal)))

theorem no_example_state {t q : Nat} (ht : t ≤ 3) (hq : q ≤ 2) : ¬exampleData.state t q :=
  have h := Nat.le_succ_of_le hq
  unmarked (place_lt (by decide : 1 < 6) ht h (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    (table_at 3 probe 1 ht h (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))

theorem no_example_cell {t i a : Nat} (ht : t ≤ 3) (hi : i ≤ 3) (ha : a ≤ 2) :
    ¬exampleData.cell t i a :=
  have h := Nat.le_succ_of_le ha
  unmarked (place_lt (by decide : 3 < 6) ht hi h (Nat.zero_le _) (Nat.zero_le _))
    (table_at 3 probe 3 ht hi h (Nat.zero_le _) (Nat.zero_le _))

end PNP.Pure.Tape.Universal.Strict

#print axioms PNP.Pure.Tape.Universal.Strict.signal_digits
#print axioms PNP.Pure.Tape.Universal.Strict.example_read
#print axioms PNP.Pure.Tape.Universal.Strict.light_false
#print axioms PNP.Pure.Tape.Universal.Strict.signal_on
#print axioms PNP.Pure.Tape.Universal.Strict.example_header
#print axioms PNP.Pure.Tape.Universal.Strict.example_gap
#print axioms PNP.Pure.Tape.Universal.Strict.example_shape
#print axioms PNP.Pure.Tape.Universal.Strict.example_head
#print axioms PNP.Pure.Tape.Universal.Strict.no_example_flag
#print axioms PNP.Pure.Tape.Universal.Strict.probe_head
#print axioms PNP.Pure.Tape.Universal.Strict.probe_signal
#print axioms PNP.Pure.Tape.Universal.Strict.unmarked
#print axioms PNP.Pure.Tape.Universal.Strict.no_example_state
#print axioms PNP.Pure.Tape.Universal.Strict.no_example_cell
