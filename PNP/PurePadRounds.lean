import PNP.PurePadVisit

/-!
# Multiplication by the length of the original input

At the beginning of outer visit i, exactly a*i output positions
have been marked. During that visit, the first j inner iterations
increase the number to a*i+j. Each return scan uses the fixed
origin flag. The case of an empty input or prefix needs no exception.
-/

namespace PNP.Pure.Tape.Pad.Prefix

variable {Q Γ : Type} {n : Nat}

def passTime (n a : Nat) := tour a + tour (a*n)

def roundTime (n a : Nat) := tour n + passTime n a * a + closeTime a

def expense (single : Bool) (n a : Nat) :=
  1 + if single then tour a else roundTime n a * n + tour n

def usedInputs (single : Bool) (n : Nat) := if single then 0 else n

theorem tour_mono {d e : Nat} (h : d ≤ e) : tour d ≤ tour e :=
  Nat.add_le_add (Nat.succ_le_succ h) (Nat.succ_le_succ h)

theorem tour_poly : Poly tour :=
  have p := Poly.variableN.add (.constant 1)
  p.add p

theorem close_poly : Poly closeTime :=
  have one := Poly.constant 1
  (Poly.variableN.add one).add (one.add ((Poly.constant 2).mul Poly.variableN))

theorem expense_poly {p : Nat → Nat} (h : Poly p) (single : Bool) :
    Poly (fun n => expense single n (p n)) :=
  have one := Poly.constant 1
  have pass := (tour_poly.compose h).add (tour_poly.compose (h.mul .variableN))
  have cycle := (tour_poly.add (pass.mul h)).add (close_poly.compose h)
  match single with
  | true => one.add (tour_poly.compose h)
  | false => one.add ((cycle.mul .variableN).add tour_poly)

variable (M : Machine Q Γ) (mark : Option Bool → Γ) (x : Word n) (a : Nat)

theorem copy (i : Nat) (hi : i < n) :
    ∀ j, j ≤ a →
      Walk (machine M mark false) .inner 0 (layout M mark x a (i+1) 0 (a*i))
        .inner 0 (layout M mark x a (i+1) j (a*i+j)) (passTime n a * j)
  | 0, _ => Walk.same _ _ _ _
  | j+1, hj =>
    have le := Nat.le_of_succ_le hj
    have length : a*i+j ≤ a*n :=
      Nat.le_trans (Nat.add_le_add_left le (a*i)) (Nat.mul_le_mul_left a hi)
    have visitOne := (visit M mark x a (i+1) j (a*i+j) hj).follow
      (grow M mark false x a (i+1) (j+1) (a*i+j))
    (copy i hi j le).follow
      (visitOne.weaken (Nat.add_le_add (tour_mono le) (tour_mono length)))

theorem round (i : Nat) (hi : i < n) :
    Walk (machine M mark false) .outer 0 (layout M mark x a i 0 (a*i))
      .outer 0 (layout M mark x a (i+1) 0 (a*(i+1))) (roundTime n a) :=
  have pick := (choose M mark x a i (a*i) hi).weaken (tour_mono (Nat.le_of_lt hi))
  (pick.follow (copy M mark x a i hi a (Nat.le_refl _))).follow
    (close M mark x a (i+1) (a*i+a))

theorem rounds :
    ∀ i, i ≤ n →
      Walk (machine M mark false) .outer 0 (layout M mark x a 0 0 0)
        .outer 0 (layout M mark x a i 0 (a*i)) (roundTime n a * i)
  | 0, _ => Walk.same _ _ _ _
  | i+1, hi => (rounds i (Nat.le_of_succ_le hi)).follow (round M mark x a i hi)

theorem prepare (single : Bool) :
    Walk (machine M mark single) .boot 0 (before M mark x a (initial single a))
      (.run M.start) 0 (layout M mark x a (usedInputs single n) 0 (target single n a))
      (expense single n a) :=
  match single with
  | true => (boot M mark true x a a).follow (grow M mark true x a 0 0 a)
  | false =>
    have all := (rounds M mark x a n (Nat.le_refl _)).follow (exit M mark x a (a*n))
    (boot M mark false x a 0).follow (all.change
      (fun d => congrArg (fun w => layout M mark x a n 0 w d) (Nat.mul_comm a n)))

theorem prepared (single : Bool) :
    ∃ i, i ≤ expense single n a ∧
      Shadow State.run Symbol.value
        (march (machine M mark single)
          (seed (machine M mark single) (tagged M mark single) x a) i)
        (seed M mark x (target single n a)) :=
  have init : Matches (seed (machine M mark single) (tagged M mark single) x a)
      .boot 0 (before M mark x a (initial single a)) :=
    ⟨rfl,rfl,initial_cell M mark single x a⟩
  ((prepare M mark x a single).begin init).elim fun i hi =>
    ⟨i,hi.1,hi.2.1,hi.2.2.1,fun d =>
      (congrArg Symbol.value (hi.2.2.2 d)).trans
        (payload M mark x a (usedInputs single n) 0 (target single n a) d)⟩

end PNP.Pure.Tape.Pad.Prefix

#print axioms PNP.Pure.Tape.Pad.Prefix.tour_mono
#print axioms PNP.Pure.Tape.Pad.Prefix.tour_poly
#print axioms PNP.Pure.Tape.Pad.Prefix.close_poly
#print axioms PNP.Pure.Tape.Pad.Prefix.expense_poly
#print axioms PNP.Pure.Tape.Pad.Prefix.copy
#print axioms PNP.Pure.Tape.Pad.Prefix.round
#print axioms PNP.Pure.Tape.Pad.Prefix.rounds
#print axioms PNP.Pure.Tape.Pad.Prefix.prepare
#print axioms PNP.Pure.Tape.Pad.Prefix.prepared
