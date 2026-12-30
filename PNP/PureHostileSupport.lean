import PNP.PureHostileSignals

/-!
# A shared program of size s depends on at most s + 1 input pins

A free constant contributes no pins. A paid gate only needs both
arguments when the new wire is in the support of the continuation.
In that case removing this wire first saves at least one place.
Only binary gates can increase the support. The result is a list,
so no decidable equality on the wire type is required.
-/

namespace PNP.Pure.Hostile

variable {W : Type}

def Determines (p : Program W) (l : List W) :=
  ∀ x y : Input W, (∀ i ∈ l, x i = y i) → output p x = output p y

def oldPins : List (Option W) → List W :=
  List.foldr (fun
    | none, tail => tail
    | some i, tail => i::tail) []

theorem retain : ∀ (l : List (Option W)) (i : W), some i ∈ l → i ∈ oldPins l
  | [], _, mem => nomatch mem
  | none::l, i, .tail _ mem => retain l i mem
  | some _::_, _, .head _ => .head _
  | some _::l, i, .tail _ mem => .tail _ (retain l i mem)

theorem old_bound : ∀ l : List (Option W), (oldPins l).length ≤ l.length
  | [] => Nat.le_refl _
  | none::l => Nat.le_succ_of_le (old_bound l)
  | some _::l => Nat.succ_le_succ (old_bound l)

theorem used_or_absent : ∀ l : List (Option W),
    (oldPins l).length < l.length ∨ ¬none ∈ l
  | [] => .inr fun mem => nomatch mem
  | none::l => .inl (Nat.lt_succ_of_le (old_bound l))
  | some _::l => (used_or_absent l).elim
      (fun lt => .inl (Nat.succ_lt_succ lt))
      (fun absent => .inr fun | .tail _ mem => absent mem)

theorem after_binding {l : List (Option W)} {x y : Input W} {b c : Bool}
    (old : ∀ i ∈ oldPins l, x i = y i) (new : none ∈ l → b = c) :
    ∀ i ∈ l, extend x b i = extend y c i
  | none, mem => new mem
  | some i, mem => old i (retain l i mem)

theorem arity_bound (p : Program W) :
    ∃ l, l.length + p.negs ≤ p.size+1 ∧ Determines p l :=
  Program.rec (motive := fun _ r => ∃ l, l.length + r.negs ≤ r.size+1 ∧ Determines r l)
    (fun i => ⟨[i], Nat.le_refl _, fun _ _ h => h i (.head _)⟩)
    (fun b _ ih => ih.elim fun l hl =>
      ⟨oldPins l, Nat.le_trans (Nat.add_le_add_right (old_bound l) _) hl.1, fun x y h =>
        hl.2 (extend x b) (extend y b) (after_binding h (fun _ => rfl))⟩)
    (fun op i j _ ih => ih.elim fun l hl =>
      (used_or_absent l).elim
        (fun used =>
          have low := Nat.le_trans (Nat.add_le_add_right used _) hl.1
          ⟨i::j::oldPins l, Nat.le_trans (Nat.le_of_eq (Nat.succ_add _ _))
            (Nat.succ_le_succ low), fun x y h =>
              hl.2 (extend x (combine op (x i) (x j))) (extend y (combine op (y i) (y j)))
                (after_binding (fun w mem => h w (.tail _ (.tail _ mem))) fun _ =>
                  congr (congrArg (combine op) (h i (.head _))) (h j (.tail _ (.head _))))⟩)
        (fun absent =>
          have low := Nat.le_trans (Nat.add_le_add_right (old_bound l) _) hl.1
          ⟨oldPins l, Nat.le_succ_of_le low, fun x y h =>
            hl.2 (extend x (combine op (x i) (x j))) (extend y (combine op (y i) (y j)))
              (after_binding h (fun mem => False.elim (absent mem)))⟩))
    (fun i _ ih => ih.elim fun l hl =>
      (used_or_absent l).elim
        (fun used =>
          have low := Nat.le_trans (Nat.add_le_add_right used _) hl.1
          ⟨i::oldPins l, Nat.succ_le_succ low, fun x y h =>
            hl.2 (extend x (!x i)) (extend y (!y i))
              (after_binding (fun w mem => h w (.tail _ mem))
                (fun _ => congrArg Bool.not (h i (.head _))))⟩)
        (fun absent =>
          have low := Nat.le_trans (Nat.add_le_add_right (old_bound l) _) hl.1
          ⟨oldPins l, Nat.succ_le_succ low, fun x y h =>
            hl.2 (extend x (!x i)) (extend y (!y i))
              (after_binding h (fun mem => False.elim (absent mem)))⟩)) p

theorem pin_bound (p : Program W) : ∃ l, l.length ≤ p.size+1 ∧ Determines p l :=
  (arity_bound p).elim fun l h =>
    ⟨l, Nat.le_trans (Nat.le_add_right _ _) h.1, h.2⟩

end PNP.Pure.Hostile

#print axioms PNP.Pure.Hostile.retain
#print axioms PNP.Pure.Hostile.old_bound
#print axioms PNP.Pure.Hostile.used_or_absent
#print axioms PNP.Pure.Hostile.after_binding
#print axioms PNP.Pure.Hostile.arity_bound
#print axioms PNP.Pure.Hostile.pin_bound
