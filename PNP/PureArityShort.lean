import PNP.PureArityPreference

/-!
# A shorter support unless there are preferred directions

A program of binary cost b either depends on at most b distinct inputs
or has a preferred direction for every input. The proof treats the fresh
wire at each gate separately from the earlier wires. Reusing either
argument elsewhere in the continuation saves one support position.
-/

namespace PNP.Pure.Arity

open Hostile

variable {W : Type} {l : List (Option W)} {t : List W}
variable {r : Program (Option W)} {i j : W}

theorem gate_pins (op : Bin) (fixed : Determines r l)
    (old : ∀ a ∈ oldPins l, a ∈ t) (fresh : none ∈ l → i ∈ t ∧ j ∈ t) :
    Determines (.gate op i j r) t :=
  fun x y eq => fixed (extend x (combine op (x i) (x j)))
    (extend y (combine op (y i) (y j))) <|
    after_binding (fun a mem => eq a (old a mem)) fun use =>
      congr (congrArg (combine op) (eq i (fresh use).1)) (eq j (fresh use).2)

theorem inv_pins (fixed : Determines r l) (old : ∀ a ∈ oldPins l, a ∈ t)
    (fresh : none ∈ l → i ∈ t) : Determines (.inv i r) t :=
  fun x y eq => fixed (extend x (!x i)) (extend y (!y i)) <|
    after_binding (fun a mem => eq a (old a mem)) fun use =>
      congrArg Bool.not (eq i (fresh use))

theorem short_const (b : Bool) (small : Short r) : Short (.const b r) :=
  small.elim fun pins h =>
    ⟨oldPins pins, Nat.le_trans (Nat.add_le_add_right (old_bound pins) _) h.1,
      fun x y eq => h.2 (extend x b) (extend y b) (after_binding eq (fun _ => rfl))⟩

theorem short_gate (op : Bin) (i j : W) (small : Short r) :
    Short (.gate op i j r) :=
  small.elim fun pins h =>
    (used_or_absent pins).elim
      (fun used =>
        have saved := Nat.le_trans (Nat.add_le_add_right used _) h.1
        ⟨i::j::oldPins pins,
          Nat.le_trans (Nat.le_of_eq (Nat.succ_add _ _)) (Nat.succ_le_succ saved),
          gate_pins op h.2 (fun _ mem => .tail _ (.tail _ mem))
            (fun _ => ⟨.head _, .tail _ (.head _)⟩)⟩)
      (fun absent =>
        have saved := Nat.le_trans (Nat.add_le_add_right (old_bound pins) _) h.1
        ⟨oldPins pins, Nat.le_succ_of_le saved,
          gate_pins op h.2 (fun _ mem => mem) (fun mem => False.elim (absent mem))⟩)

theorem short_inv (i : W) (small : Short r) : Short (.inv i r) :=
  small.elim fun pins h =>
    (used_or_absent pins).elim
      (fun used =>
        have saved := Nat.le_trans (Nat.add_le_add_right used _) h.1
        ⟨i::oldPins pins, Nat.succ_le_succ saved,
          inv_pins h.2 (fun _ mem => .tail _ mem) (fun _ => .head _)⟩)
      (fun absent =>
        have saved := Nat.le_trans (Nat.add_le_add_right (old_bound pins) _) h.1
        ⟨oldPins pins, Nat.succ_le_succ saved,
          inv_pins h.2 (fun _ mem => mem) (fun mem => False.elim (absent mem))⟩)

variable [DecidableEq W]

theorem classify_gate (op : Bin) (i j : W) (best : Preferred r) :
    Short (.gate op i j r) ∨ Preferred (.gate op i j r) :=
  (arity_bound r).elim fun pins h =>
    (used_or_absent pins).elim
      (fun used =>
        have saved := Nat.le_trans (Nat.add_le_add_right used _) h.1
        (either_mem i (oldPins pins)).elim
          (fun hit => .inl ⟨j::oldPins pins, saved,
            gate_pins op h.2 (fun _ mem => .tail _ mem)
              (fun _ => ⟨.tail _ hit, .head _⟩)⟩)
          (fun left =>
            (either_mem j (oldPins pins)).elim
              (fun hit => .inl ⟨i::oldPins pins, saved,
                gate_pins op h.2 (fun _ mem => .tail _ mem)
                  (fun _ => ⟨.head _, .tail _ hit⟩)⟩)
              (fun right => .inr (favor_gate op left right h.2 best))))
      (fun absent =>
        have saved := Nat.le_trans (Nat.add_le_add_right (old_bound pins) _) h.1
        .inl ⟨oldPins pins, saved,
          gate_pins op h.2 (fun _ mem => mem) (fun mem => False.elim (absent mem))⟩)

theorem classify_inv (i : W) (best : Preferred r) :
    Short (.inv i r) ∨ Preferred (.inv i r) :=
  (arity_bound r).elim fun pins h =>
    (used_or_absent pins).elim
      (fun used =>
        have saved := Nat.le_trans (Nat.add_le_add_right used _) h.1
        (either_mem i (oldPins pins)).elim
          (fun hit => .inl ⟨oldPins pins,
            Nat.le_trans (Nat.le_of_eq (Nat.succ_add _ _).symm) saved,
            inv_pins h.2 (fun _ mem => mem) (fun _ => hit)⟩)
          (fun absent => .inr (favor_inv absent h.2 best)))
      (fun absent => .inr (unused_inv i absent h.2 best))

theorem short_or_preferred (p : Program W) : Short p ∨ Preferred p :=
  Program.rec (motive := fun V t => DecidableEq V → Short t ∨ Preferred t)
    (fun i _ => .inr ⟨fun _ => true, fun _ _ step hit => step i hit⟩)
    (fun b _ ih inst =>
      letI := inst
      (ih inferInstance).elim (fun h => .inl (short_const b h))
        (fun h => .inr (favor_const b h)))
    (fun op a b _ ih inst =>
      letI := inst
      (ih inferInstance).elim (fun h => .inl (short_gate op a b h)) (classify_gate op a b))
    (fun a _ ih inst =>
      letI := inst
      (ih inferInstance).elim (fun h => .inl (short_inv a h)) (classify_inv a))
    p inferInstance

end PNP.Pure.Arity

#print axioms PNP.Pure.Arity.gate_pins
#print axioms PNP.Pure.Arity.inv_pins
#print axioms PNP.Pure.Arity.short_const
#print axioms PNP.Pure.Arity.short_gate
#print axioms PNP.Pure.Arity.short_inv
#print axioms PNP.Pure.Arity.classify_gate
#print axioms PNP.Pure.Arity.classify_inv
#print axioms PNP.Pure.Arity.short_or_preferred
