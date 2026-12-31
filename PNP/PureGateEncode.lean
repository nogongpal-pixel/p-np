import PNP.PureGateWire

/-!
# From shared circuits to records

Constants reuse the two fixed cells. Only binary gates and inverters
advance the instruction number. When the program ends early, subsequent
instructions are inessential and the final copy retains its source.
-/

namespace PNP.Pure.Tape.TraceBound.Gate

variable {W : Type} {n s i : Nat} {r : W → Nat}

def Packs (n s i : Nat) (r : W → Nat) (f : Input W → Bool) :=
  ∃ P, (∀ j, i ≤ j → j ≤ s → FitsAt n j (P j)) ∧ Reads n s i P r f

theorem Packs.here (h : Ready n i r) (a : W) :
    Packs n s i r (fun x => x a) := by
  refine ⟨fun _ => ⟨r a, r a, true, false⟩, ?_, ?_⟩
  · intro j e _
    have lt := Nat.lt_of_lt_of_le (h a) (slot_mono n e)
    exact ⟨lt, lt⟩
  · intro v x t lab
    exact t.2.2.2.trans (lab a)

theorem Packs.constant {g : Input (Option W) → Bool} (b : Bool)
    (h : Packs n s i (bindWire r (constWire n b)) g) :
    Packs n s i r (fun x => g (extend x b)) := by
  obtain ⟨P, a, e⟩ := h
  exact ⟨P, a, e.constant b⟩

theorem Packs.advance {f : Input W → Bool} {g : Input (Option W) → Bool} (d : i < s)
    (u : Ins) (fit : FitsAt n i u) (e : ∀ v x, Labelled r v x → u.run v = f x)
    (h : Packs n s (i+1) (bindWire r (slot n i)) g) :
    Packs n s i r (fun x => g (extend x (f x))) := by
  obtain ⟨P, a, old⟩ := h
  let Q : Plan := fun j => if j = i then u else P j
  have later : ∀ j, i+1 ≤ j → Q j = P j :=
    fun _ hj => ite_eq_right (Nat.ne_of_gt hj)
  have now : Q i = u := ite_eq_left rfl
  refine ⟨Q, ?_, (old.replace d later).advance d ?_⟩
  · intro j lo hi
    cases Nat.lt_or_eq_of_le lo with
    | inl l =>
      rw [later j l]
      exact a j l hi
    | inr l =>
      rw [← l, now]
      exact fit
  · rw [now]
    exact e

def kind : Bin → Bool
  | .both => false
  | .either => true

theorem kind_eval (op : Bin) (a b : Bool) : logic true (kind op) a b = combine op a b := by
  cases op <;> rfl

theorem next_cost {i k s : Nat} (h : i + (k+1) ≤ s) : (i+1) + k ≤ s := by
  rw [Nat.succ_add]
  exact h

theorem pack_program (p : Program W) (h : Ready n i r) (d : i + p.size ≤ s) :
    Packs n s i r (output p) := by
  induction p generalizing i with
  | output a => exact Packs.here h a
  | const b p ih =>
    exact Packs.constant b (ih (h.bind (constWire_lt n i b)) d)
  | gate op a b p ih =>
    have cost : i+1+p.size ≤ s := next_cost d
    have pos : i < s := Nat.le_trans (Nat.le_add_right (i+1) p.size) cost
    refine Packs.advance (f := fun x => combine op (x a) (x b)) pos
      ⟨r a, r b, true, kind op⟩ ⟨h a, h b⟩ ?_ (ih h.next cost)
    intro v x lab
    change logic true (kind op) (v (r a)) (v (r b)) = _
    rw [lab a, lab b, kind_eval]
  | inv a p ih =>
    have cost : i+1+p.size ≤ s := next_cost d
    have pos : i < s := Nat.le_trans (Nat.le_add_right (i+1) p.size) cost
    refine Packs.advance (f := fun x => !(x a)) pos
      ⟨r a, r a, false, false⟩ ⟨h a, h a⟩ ?_ (ih h.next cost)
    intro v x lab
    change (!(v (r a))) = _
    rw [lab a]

theorem design_of_program (p : Program (Pin n)) (h : p.size ≤ s) :
    ∃ T, Design n s T ∧ Presents n s T p := by
  have ok : Ready n 0 index := fun a => Nat.lt_trans (index_lt a) (raw_lt n 0)
  have cost : 0 + p.size ≤ s := by rw [Nat.zero_add]; exact h
  obtain ⟨P, fit, e⟩ := pack_program p ok cost
  have d : Fits n s P := fun i hi => fit i (Nat.zero_le _) hi
  exact ⟨table n s P, d.stamped.design, d.stamped.presents e⟩

end PNP.Pure.Tape.TraceBound.Gate

#print axioms PNP.Pure.Tape.TraceBound.Gate.Packs.here
#print axioms PNP.Pure.Tape.TraceBound.Gate.Packs.constant
#print axioms PNP.Pure.Tape.TraceBound.Gate.Packs.advance
#print axioms PNP.Pure.Tape.TraceBound.Gate.kind_eval
#print axioms PNP.Pure.Tape.TraceBound.Gate.next_cost
#print axioms PNP.Pure.Tape.TraceBound.Gate.pack_program
#print axioms PNP.Pure.Tape.TraceBound.Gate.design_of_program
