import PNP.PurePeak

/-!
# Maximality against all Boolean functions on the finite cube

Inputs are compared at each pin. This avoids identifying functions by
an extensionality principle.
-/

namespace PNP.Pure.Tape.Peak

open TraceBound Universal Lift

variable {N n m s t i j k a b : Nat}
variable {F : Family} {W : Type} {x y : Word n}

def Respects (g : Word n → Bool) := ∀ u v, Same u v → g u = g v

theorem extend_same {u v : Input W} {a b : Bool} (eq : ∀ i, u i = v i)
    (bit : a = b) : ∀ j, extend u a j = extend v b j
  | none => bit
  | some i => eq i

theorem output_respects (p : Program W) {u v : Input W} (eq : ∀ i, u i = v i) :
    output p u = output p v := by
  induction p with
  | output i => exact eq i
  | const b p ih => exact ih (extend_same eq rfl)
  | gate op i j p ih =>
    exact ih (extend_same eq (show combine op (u i) (u j) = combine op (v i) (v j) by
      rw [eq i, eq j]))
  | inv i p ih => exact ih (extend_same eq (congrArg (!·) (eq i)))

def chart (g : Word n → Bool) : Bits := fun j => g (fun i => dig j i.val)

theorem chart_at {g : Word n → Bool} (h : Respects g) (x : Word n) :
    chart g (value x) = g x :=
  h _ _ fun i => (dig_value x i.val).trans (in_word x i.isLt)


def Dominates (n s : Nat) := ∀ g : Word n → Bool, Respects g →
  ∃ p : Program (Fin n), p.size ≤ s ∧ ∀ x, output p x = g x

def Compresses (n s : Nat) := ∀ q : Program (Fin n),
  ∃ p : Program (Fin n), p.size ≤ s ∧ ∀ x, output p x = output q x

theorem dominates (n s : Nat) : (∀ g, Fits n g s) ↔ Dominates n s := by
  constructor
  · intro all g same
    obtain ⟨p,le,ok⟩ := all (chart g)
    exact ⟨p,le,fun x => (ok x).trans (chart_at same x)⟩
  · intro all g
    obtain ⟨p,_,ok⟩ := table_bound n g
    obtain ⟨q,le,yes⟩ := all (output p) (fun _ _ h => output_respects p h)
    exact ⟨q,le,fun x => (yes x).trans (ok x)⟩

theorem compresses (n s : Nat) : Dominates n s ↔ Compresses n s := by
  refine ⟨fun h p => h (output p) (fun _ _ eq => output_respects p eq),?_⟩
  intro rule
  apply (dominates _ _).mp
  intro f
  obtain ⟨p,_,ok⟩ := table_bound n f
  obtain ⟨q,le,yes⟩ := rule p
  exact ⟨q,le,fun x => (yes x).trans (ok x)⟩

theorem against_functions : Hardest F n ↔
    ∀ p : Program (Fin n), Solves p (F n) → Dominates n p.size :=
  ⟨fun h p ok => (dominates _ _).mp (h p ok),
   fun h p ok => (dominates _ _).mpr (h p ok)⟩

theorem against_circuits : Hardest F n ↔
    ∀ p : Program (Fin n), Solves p (F n) → Compresses n p.size :=
  ⟨fun h p ok => (compresses _ _).mp (against_functions.mp h p ok),
   fun h => against_functions.mpr fun p ok => (compresses _ _).mpr (h p ok)⟩

theorem agrees_best (best : Hardest F n) {s : Nat} :
    (∃ p : Program (Fin n), p.size ≤ s ∧ Solves p (F n)) → Dominates n s := by
  rintro ⟨p,le,ok⟩ g ext
  obtain ⟨q,l,h⟩ := against_functions.mp best p ok g ext
  exact ⟨q,Nat.le_trans l le,h⟩

theorem maximal_cost (n s : Nat) : Dominates n s ↔
    ∃ p : Program (Fin n), p.size ≤ s ∧ Solves p (maximal n) := by
  refine ⟨?_,agrees_best (hardest _)⟩
  intro h
  obtain ⟨q,ok⟩ := has_program n
  obtain ⟨p,le,eq⟩ := (compresses _ _).mp h q
  exact ⟨p,le,fun x => (ok x).trans (bit_congr (eq x).symm)⟩

theorem against_maximal : Hardest F n ↔ ∀ p : Program (Fin n), Solves p (F n) →
    ∃ q : Program (Fin n), q.size ≤ p.size ∧ Solves q (maximal n) :=
  ⟨fun h p ok => (maximal_cost _ _).mp (against_functions.mp h p ok),
   fun h => against_functions.mpr fun p ok => (maximal_cost _ _).mpr (h p ok)⟩

theorem below_maximal : Loss F n ↔ ∃ p : Program (Fin n), Solves p (F n) ∧
    ∀ q : Program (Fin n), Solves q (maximal n) → p.size < q.size := by
  constructor
  · rintro ⟨p,ok,g,diff⟩
    refine ⟨p,ok,fun q yes => Nat.lt_of_not_ge fun le => ?_⟩
    exact diff ((hardest n q yes g).mono le)
  · rintro ⟨p,ok,lt⟩
    obtain ⟨s,_,f,top⟩ := optimum n
    refine ⟨p,ok,f,fun fit => ?_⟩
    obtain ⟨q,le,yes⟩ := (top.2 f).1
    exact Nat.not_lt_of_le (Nat.le_trans le (top.le fit))
      (lt q fun x => (top.bit x).trans (bit_congr (yes x).symm))

end PNP.Pure.Tape.Peak

#print axioms PNP.Pure.Tape.Peak.extend_same
#print axioms PNP.Pure.Tape.Peak.output_respects
#print axioms PNP.Pure.Tape.Peak.chart_at
#print axioms PNP.Pure.Tape.Peak.dominates
#print axioms PNP.Pure.Tape.Peak.compresses
#print axioms PNP.Pure.Tape.Peak.against_functions
#print axioms PNP.Pure.Tape.Peak.against_circuits
#print axioms PNP.Pure.Tape.Peak.agrees_best
#print axioms PNP.Pure.Tape.Peak.maximal_cost
#print axioms PNP.Pure.Tape.Peak.against_maximal
#print axioms PNP.Pure.Tape.Peak.below_maximal
