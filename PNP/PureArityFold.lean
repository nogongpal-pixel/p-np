import PNP.PureArityLevels

/-!
# Halving the number of ordered levels

For each assignment the middle bit selects the half in which the
predicate can hold. The same bit controls every level. The resulting
existence proof counts only inversions, with no gate-size conclusion.
-/

namespace PNP.Pure.Arity

variable {W X : Type} {e : X → Input W} {s : X → Bool}
variable {U V : Nat → X → Prop} {b k i : Nat}

theorem folded_levels (full : Levels e (b+b) U V) (pivot : k+1 = b)
    (middle : ∀ x, ¬V k x ↔ s x = true) :
    Levels (supply e s) b (folded b s U) (folded b s V) :=
  ⟨fun j lt =>
    have left := full.1 j (Nat.lt_of_lt_of_le lt (Nat.le_add_right b b))
    have right := full.1 (b+j) (Nat.add_lt_add_left lt b)
    have low : k < b+j :=
      Nat.le_trans (Nat.le_of_eq pivot) (Nat.le_add_right _ _)
    have closed : ∀ x, s x = true → ¬U (b+j) x :=
      fun x hit yes => (middle x).mpr hit
        (full.2.2.1 k _ low (Nat.add_lt_add_left lt b) x yes)
    ⟨select_positive left.1 right.1 closed,
     select_positive left.2 right.2 (fun x hit yes =>
       closed x hit (full.2.1 _ (Nat.add_lt_add_left lt b) x yes))⟩,
   fun _ lt x => full.2.1 _ (selected_lt s x lt) x,
   fun _ _ lt bound x =>
     full.2.2.1 _ _ (selected_strict b s x lt) (selected_lt s x bound) x,
   fun j last x bad =>
     have yes : V (selected b s x j) x := bad
     if h : s x = true then
       have eq : selected b s x j = k :=
         (ite_eq_left h).trans (Nat.succ.inj (last.trans pivot.symm))
       (middle x).mpr h (eq ▸ yes)
     else
       have eq : selected b s x j = b+j := ite_eq_right h
       full.2.2.2 (b+j) (congrArg (b + ·) last) x (eq ▸ yes)⟩

theorem first_half (full : Levels e (b+b) U V) (pivot : k+1 = b)
    (lt : i < b) (x : X) (no : ¬V i x) : ¬V k x :=
  fun yes =>
    have le : i ≤ k := Nat.le_of_lt_succ (Nat.lt_of_lt_of_eq lt pivot.symm)
    have bound : k < b+b := Nat.le_trans (Nat.le_of_eq pivot) (Nat.le_add_right _ _)
    (Nat.lt_or_eq_of_le le).elim
      (fun low => no (full.2.2.1 _ _ low bound x (full.2.1 _ bound x yes)))
      (fun eq => no (eq.symm ▸ yes))

theorem between_fold (full : Levels e (b+b) U V) (pivot : k+1 = b)
    (middle : ∀ x, ¬V k x ↔ s x = true) (x : X) :
    Between (b+b) U V x ↔ Between b (folded b s U) (folded b s V) x :=
  ⟨fun yes => yes.elim fun j hj =>
    have keep : ∀ l, l < b → selected b s x l = j →
        Between b (folded b s U) (folded b s V) x :=
      fun l lt eq =>
        have here : U (selected b s x l) x ∧ ¬V (selected b s x l) x :=
          eq.symm ▸ hj.2
        ⟨l, lt, here⟩
    (Nat.lt_or_ge j b).elim
      (fun lt => keep _ lt (ite_eq_left ((middle x).mp (first_half full pivot lt x hj.2.2))))
      (fun ge => (difference ge).elim fun l eq =>
        have lt : l < b := Nat.lt_of_add_lt_add_left
          (Nat.lt_of_le_of_lt (Nat.le_of_eq eq.symm) hj.1)
        have yes := full.2.2.1 k j (Nat.le_trans (Nat.le_of_eq pivot) ge) hj.1 x hj.2.1
        have no : ¬s x = true := fun hit => (middle x).mpr hit yes
        keep l lt ((ite_eq_right no).trans eq.symm)),
   fun yes => yes.elim fun j hj => ⟨selected b s x j, selected_lt _ _ hj.1, hj.2⟩⟩

theorem level_base (h : Levels e 1 U V) : Positive e (Between 1 U V) :=
  (h.1 0 (Nat.lt_succ_self 0)).1.elim fun p hp =>
    ⟨p, hp.1, fun x =>
      Iff.trans (show Between 1 U V x ↔ U 0 x from
        ⟨fun yes => yes.elim fun j hj =>
           have zero : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj.1)
           zero ▸ hj.2.1,
         fun yes => ⟨0,Nat.lt_succ_self _,yes,h.2.2.2 _ rfl x⟩⟩)
        (hp.2 x)⟩

theorem level_count (a : Nat) : ∀ {W : Type} {e : X → Input W} {U V : Nat → X → Prop},
    Levels e (2^a) U V →
    ∃ p : Program W, p.negs = a ∧ OnPins e p (Between (2^a) U V) :=
  Nat.rec (motive := fun n => ∀ {W : Type} {e : X → Input W} {U V : Nat → X → Prop},
      Levels e (2^n) U V →
      ∃ p : Program W, p.negs = n ∧ OnPins e p (Between (2^n) U V))
    (fun h => level_base h)
    (fun n ih {_} {e} {U V} h =>
      have total : 2^(n+1) = 2^n + 2^n := (Nat.pow_succ _ _).trans (Nat.mul_two _)
      have full : Levels e (2^n+2^n) U V := total ▸ h
      let k := (2^n).pred
      have pivot : k+1 = 2^n := Nat.succ_pred_eq_of_pos (Nat.pow_pos (Nat.zero_lt_succ _))
      have lt : k < 2^n+2^n := Nat.le_trans (Nat.le_of_eq pivot) (Nat.le_add_right _ _)
      (middle_bit (full.1 k lt).2).elim fun p hp =>
        let s := fun x => output p (e x)
        have central : ∀ x, ¬V k x ↔ s x = true := hp.2
        (ih (folded_levels full pivot central)).elim fun q hq =>
          ⟨stitch p q, (stitch_negs _ _).trans (add_eq hq.1 hp.1), fun x =>
            have equiv : Between (2^(n+1)) U V x ↔
                Between (2^n) (folded _ s U) (folded _ s V) x :=
              total.symm ▸ between_fold full pivot central x
            equiv.trans ((hq.2 x).trans (bit_congr (stitch_eval p q (e x))).symm)⟩)
    a

end PNP.Pure.Arity

#print axioms PNP.Pure.Arity.folded_levels
#print axioms PNP.Pure.Arity.first_half
#print axioms PNP.Pure.Arity.between_fold
#print axioms PNP.Pure.Arity.level_base
#print axioms PNP.Pure.Arity.level_count
