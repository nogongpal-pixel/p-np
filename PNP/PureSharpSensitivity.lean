import PNP.PureSharpCount

/-!
# Sensitivity at two assignments with the same output

A bypass is an old wire still used by the continuation of a gate.
Without a bypass, changing an input that affects the final result
must change the freshly computed bit. For AND and OR, the other
operand must then have its neutral value.
-/

namespace PNP.Pure.Tape.TraceBound.Sharp

open Hostile

variable {W : Type} {p : Program W} {q : Program (Option W)}
  {l : List (Option W)} {f : Input W → Bool} {i j : W} {x y : Input W}

def Only (i : W) (x y : Input W) := ∀ j, j ≠ i → x j = y j

def SensitiveAt (p : Program W) (x : Input W) (i : W) :=
  ∃ y : Input W, Only i x y ∧ output p x ≠ output p y

def Twin (p : Program W) (x y : Input W) (i : W) :=
  x i ≠ y i ∧ SensitiveAt p x i ∧ SensitiveAt p y i

def Binds (p : Program W) (q : Program (Option W)) (f : Input W → Bool) :=
  ∀ x, output p x = output q (extend x (f x))

theorem on_old (same : Binds p q f) (uses : Determines q l)
    (quiet : none ∈ l → ∀ u v, Only i u v → f u = f v)
    (hit : SensitiveAt p x i) : SensitiveAt q (extend x (f x)) (some i) := by
  obtain ⟨z,only,diff⟩ := hit
  refine ⟨extend z (f x),?_,?_⟩
  · rintro (_ | j) ne
    · rfl
    · exact only j (fun eq => ne (congrArg some eq))
  · have last := uses (extend z (f x)) (extend z (f z))
      (after_binding (fun _ _ => rfl) (fun live => quiet live x z only))
    exact fun eq => diff ((same x).trans (eq.trans (last.trans (same z).symm)))

theorem twin_old (same : Binds p q f) (uses : Determines q l)
    (quiet : none ∈ l → ∀ u v, Only i u v → f u = f v) (hit : Twin p x y i) :
    Twin q (extend x (f x)) (extend y (f y)) (some i) :=
  ⟨hit.1,on_old same uses quiet hit.2.1,on_old same uses quiet hit.2.2⟩

theorem on_new (same : Binds p q f) (uses : Determines q l)
    (cut : i ∉ oldPins l) (hit : SensitiveAt p x i) :
    SensitiveAt q (extend x (f x)) none ∧ ∃ z, Only i x z ∧ f x ≠ f z := by
  obtain ⟨z,only,diff⟩ := hit
  have last := uses (extend x (f z)) (extend z (f z))
    (after_binding (fun j mem => only j (fun eq => cut (eq ▸ mem))) (fun _ => rfl))
  have changed : output q (extend x (f x)) ≠ output q (extend x (f z)) :=
    fun eq => diff ((same x).trans (eq.trans (last.trans (same z).symm)))
  refine ⟨⟨extend x (f z),?_,changed⟩,z,only,
    fun eq => changed (congrArg (fun b => output q (extend x b)) eq)⟩
  rintro (_ | j) ne
  · exact (ne rfl).elim
  · rfl

theorem twin_new (same : Binds p q f) (uses : Determines q l)
    (cut : i ∉ oldPins l) (hit : Twin p x y i) (diff : f x ≠ f y) :
    Twin q (extend x (f x)) (extend y (f y)) none :=
  ⟨diff,(on_new same uses cut hit.2.1).1,(on_new same uses cut hit.2.2).1⟩

def neutral : Bin → Bool
  | .both => true
  | .either => false

theorem one_side (op : Bin) {a b c : Bool} (ne : combine op a b ≠ combine op c b) :
    b = neutral op := by
  cases op <;> cases a <;> cases b <;> cases c <;> first | rfl | exact (ne rfl).elim

theorem unit_right (op : Bin) (a : Bool) : combine op a (neutral op) = a := by
  cases op <;> cases a <;> rfl

theorem symmetric (op : Bin) (a b : Bool) : combine op a b = combine op b a := by
  cases op <;> cases a <;> cases b <;> rfl

theorem idempotent (op : Bin) (a : Bool) : combine op a a = a := by
  cases op <;> cases a <;> rfl

theorem fixed_operand (op : Bin)
    (formula : ∀ v, f v = combine op (v i) (v j))
    (same : Binds p q f) (uses : Determines q l) (cut : i ∉ oldPins l)
    (hit : SensitiveAt p x i) (ne : j ≠ i) : x j = neutral op := by
  obtain ⟨z,only,diff⟩ := (on_new same uses cut hit).2
  rw [formula x,formula z,← only j ne] at diff
  exact one_side op diff

theorem gate_change [DecidableEq W] (op : Bin)
    (formula : ∀ v, f v = combine op (v i) (v j))
    (same : Binds p q f) (uses : Determines q l) (cut : i ∉ oldPins l)
    (hit : Twin p x y i) : f x ≠ f y ∧ (j = i ∨ x j = y j) := by
  if eq : j = i then
    subst j
    rw [formula x,formula y,idempotent,idempotent]
    exact ⟨hit.1,.inl rfl⟩
  else
    have first := fixed_operand op formula same uses cut hit.2.1 eq
    have last := fixed_operand op formula same uses cut hit.2.2 eq
    refine ⟨?_,.inr (first.trans last.symm)⟩
    rw [formula x,formula y,first,last,unit_right,unit_right]
    exact hit.1

end PNP.Pure.Tape.TraceBound.Sharp

#print axioms PNP.Pure.Tape.TraceBound.Sharp.on_old
#print axioms PNP.Pure.Tape.TraceBound.Sharp.twin_old
#print axioms PNP.Pure.Tape.TraceBound.Sharp.on_new
#print axioms PNP.Pure.Tape.TraceBound.Sharp.twin_new
#print axioms PNP.Pure.Tape.TraceBound.Sharp.one_side
#print axioms PNP.Pure.Tape.TraceBound.Sharp.unit_right
#print axioms PNP.Pure.Tape.TraceBound.Sharp.symmetric
#print axioms PNP.Pure.Tape.TraceBound.Sharp.idempotent
#print axioms PNP.Pure.Tape.TraceBound.Sharp.fixed_operand
#print axioms PNP.Pure.Tape.TraceBound.Sharp.gate_change
