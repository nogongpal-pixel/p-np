import PNP.PureGateValues

/-!
# Labelled wires and program suffixes

The wire labels of a suffix point to slots already available at the
start of that suffix. Multiple wires may carry the same label.
-/

namespace PNP.Pure.Tape.TraceBound.Gate

variable {W : Type}

def bindWire (r : W → Nat) (j : Nat) : Option W → Nat
  | none => j
  | some w => r w

def Labelled (r : W → Nat) (v : Bits) (x : Input W) := ∀ w, v (r w) = x w

def Ready (n i : Nat) (r : W → Nat) := ∀ w, r w < slot n i

def Tail (n s i : Nat) (P : Plan) (v : Bits) :=
  v (raw n) = false ∧ v (raw n + 1) = true ∧
  (∀ j, i ≤ j → j < s → v (slot n j) = (P j).run v) ∧ v (slot n s) = v (P s).x

def Reads (n s i : Nat) (P : Plan) (r : W → Nat) (f : Input W → Bool) :=
  ∀ v x, Tail n s i P v → Labelled r v x → v (slot n s) = f x

variable {n s i j : Nat} {v : Bits} {x : Input W} {r : W → Nat} {P Q : Plan}
  {f : Input W → Bool} {g : Input (Option W) → Bool}

theorem Labelled.bind {a : Bool} (h : Labelled r v x) (e : v j = a) :
    Labelled (bindWire r j) v (extend x a) := by
  intro w
  cases w with
  | none => exact e
  | some k => exact h k

theorem Ready.bind (h : Ready n i r) (e : j < slot n i) :
    Ready n i (bindWire r j) := by
  intro w
  cases w with
  | none => exact e
  | some k => exact h k

theorem Ready.next (h : Ready n i r) : Ready n (i+1) (bindWire r (slot n i)) := by
  have m := slot_lt n (Nat.lt_succ_self i)
  exact Ready.bind (fun w => Nat.lt_trans (h w) m) m

theorem Values.tail (h : Values n s P v) : Tail n s 0 P v :=
  ⟨h.1, h.2.1, fun j _ e => h.2.2.1 j e, h.2.2.2⟩

theorem Tail.next (h : Tail n s i P v) : Tail n s (i+1) P v :=
  ⟨h.1, h.2.1, fun j a b => h.2.2.1 j (Nat.le_of_succ_le a) b, h.2.2.2⟩

theorem Reads.replace (h : Reads n s i P r f) (d : i ≤ s)
    (e : ∀ j, i ≤ j → Q j = P j) : Reads n s i Q r f := by
  intro v x t a
  refine h v x ⟨t.1, t.2.1, ?_, ?_⟩ a
  · intro j u b
    rw [← e j u]
    exact t.2.2.1 j u b
  · rw [← e s d]
    exact t.2.2.2

theorem Reads.advance (h : Reads n s (i+1) P (bindWire r (slot n i)) g) (a : i < s)
    (e : ∀ v x, Labelled r v x → (P i).run v = f x) :
    Reads n s i P r (fun x => g (extend x (f x))) := by
  intro v x t lab
  have step := t.2.2.1 i (Nat.le_refl _) a
  exact h v _ t.next (lab.bind (step.trans (e v x lab)))

def constWire (n : Nat) (b : Bool) := if b then raw n + 1 else raw n

theorem constWire_lt (n i : Nat) (b : Bool) : constWire n b < slot n i := by
  cases b with
  | false => exact raw_lt n i
  | true => exact one_lt n i

theorem Tail.constWire (h : Tail n s i P v) (b : Bool) : v (Gate.constWire n b) = b := by
  cases b with
  | false => exact h.1
  | true => exact h.2.1

theorem Reads.constant (b : Bool) (h : Reads n s i P (bindWire r (constWire n b)) g) :
    Reads n s i P r (fun x => g (extend x b)) :=
  fun v x t lab => h v (extend x b) t (lab.bind (t.constWire b))

theorem Stamped.presents {T : Bits} {p : Program (Pin n)}
    (h : Stamped n s T P) (e : Reads n s 0 P index (output p)) :
    Presents n s T p :=
  ⟨h.rows, fun u v a d => e v u (h.values d).tail a⟩

end PNP.Pure.Tape.TraceBound.Gate

#print axioms PNP.Pure.Tape.TraceBound.Gate.Labelled.bind
#print axioms PNP.Pure.Tape.TraceBound.Gate.Ready.bind
#print axioms PNP.Pure.Tape.TraceBound.Gate.Ready.next
#print axioms PNP.Pure.Tape.TraceBound.Gate.Values.tail
#print axioms PNP.Pure.Tape.TraceBound.Gate.Tail.next
#print axioms PNP.Pure.Tape.TraceBound.Gate.Reads.replace
#print axioms PNP.Pure.Tape.TraceBound.Gate.Reads.advance
#print axioms PNP.Pure.Tape.TraceBound.Gate.constWire_lt
#print axioms PNP.Pure.Tape.TraceBound.Gate.Tail.constWire
#print axioms PNP.Pure.Tape.TraceBound.Gate.Reads.constant
#print axioms PNP.Pure.Tape.TraceBound.Gate.Stamped.presents
