import PNP.PureLiftProjection

/-!
# Substitution with shared input complements

Compute the n complements once. The projection then uses only free
pins and constants and preserves the sharing of the supplied program.
-/

namespace PNP.Pure

variable {W V X : Type} {e : X → Input V} {u : X → Input W}

def Available (e : X → Input V) (u : X → Input W) :=
  ∀ i, Run e (fun x => u x i) 0

theorem Available.push (h : Available e u) (g : X → Bool) :
    Available (supply e g) (supply u g) := by
  intro i
  cases i with
  | none => exact Run.pin _ none
  | some i => exact (h i).lift g

theorem Available.substitute (p : Program W) (h : Available e u) :
    Run e (fun x => output p (u x)) p.size := by
  induction p generalizing V with
  | output i => exact h i
  | const b _ ih =>
    exact (Run.lit (k := 0) e b).bind (ih (h.push _))
  | gate op i j _ ih =>
    exact (Run.gate op (h i) (h j)).bind (ih (h.push _))
  | inv i _ ih =>
    exact (h i).negate.bind (ih (h.push _))

theorem Poly.compose {p q : Nat → Nat} (outer : Poly p) (inner : Poly q) :
    Poly (fun n => p (q n)) := by
  induction outer with
  | constant c => exact .constant c
  | variableN => exact inner
  | add _ _ left right => exact left.add right
  | mul _ _ left right => exact left.mul right

namespace Tape.Lift

variable {n m : Nat}

theorem digit_free {e : Word n → Input V} (keep : Keeps (raw n) e)
    (neg : ∀ i, Run e (fun x => !x i) 0) (i r : Nat) :
    Run e (fun x => digit (symbol x i) r) 0 := by
  by_cases h : i < n
  · have eq : ∀ x : Word n, symbol x i = fixed (x ⟨i,h⟩) := fun _ => dite_eq_left h
    have digitEq := fun x => congrArg (fun t => digit t r) (eq x).symm
    match r with
    | 0 => exact (neg ⟨i,h⟩).agree digitEq
    | 1 => exact (keep (Run.pin (raw n) ⟨i,h⟩)).agree digitEq
    | _+2 => exact (Run.lit e false).agree digitEq
  · have eq : ∀ x : Word n, symbol x i = hole := fun _ => dite_eq_right h
    exact (Run.lit e (digit hole r)).agree fun x =>
      congrArg (fun t => digit t r) (eq x).symm

theorem project_program (p : Program (Fin (width n m))) :
    Run (raw n) (fun x => output p (encode x m)) (p.size+n) := by
  have eq := (Nat.one_mul (positions n).length).trans (positions_length n)
  refine Run.weaken (Run.list (positions n) (fun i x => !x i)
      (fun i _ => (Run.pin (k := 0) (raw n) i).negate) ?_)
    (Nat.le_of_eq (add_eq rfl eq))
  intro V e keep neg
  exact Available.substitute (u := fun x => encode x m) p
    (fun _ => digit_free keep (fun i => neg i (positions_all n i)) _ _)

variable {F G : Family} {q S : Nat → Nat}

theorem transfer (h : Embeds F G q) (n : Nat) (p : Program (Fin (width n (q n))))
    (solves : Solves p (G (width n (q n)))) :
    ∃ r : Program (Fin n), r.size ≤ p.size+n ∧ Solves r (F n) := by
  obtain ⟨r, bound, eq⟩ := project_program p
  refine ⟨r,bound,fun x => (h n x).trans ((solves _).trans ?_)⟩
  exact ⟨fun yes => (eq x).trans yes, fun yes => (eq x).symm.trans yes⟩

theorem cost_poly (len : Poly q) (size : Poly S) :
    Poly (fun n => S (width n (q n))+n) :=
  (size.compose ((Poly.constant 3).mul (Poly.variableN.add len))).add .variableN

theorem small_of_lift (h : Embeds F G q) (len : Poly q) (small : Small G) : Small F := by
  obtain ⟨S, poly, programs⟩ := small
  refine ⟨_, cost_poly len poly, ?_⟩
  intro n
  obtain ⟨p, cost, solves⟩ := programs (width n (q n))
  obtain ⟨r, le, sol⟩ := transfer h n p solves
  exact ⟨r, Nat.le_trans le (Nat.add_le_add_right cost n), sol⟩

end Tape.Lift
end PNP.Pure

#print axioms PNP.Pure.Available.substitute
#print axioms PNP.Pure.Poly.compose
#print axioms PNP.Pure.Tape.Lift.project_program
#print axioms PNP.Pure.Tape.Lift.transfer
#print axioms PNP.Pure.Tape.Lift.small_of_lift
