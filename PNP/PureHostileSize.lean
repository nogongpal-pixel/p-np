import PNP.PureHostileSignals

/-!
# A gate and certificate budget that fits the original discrepancy bound

For n at least three and s at most 2^n, both polarities of n+s bits,
two free constants, and s more gates fit within 2^(n+2) signals.
Consequently the original ceiling remains sufficient after projection.
-/

namespace PNP.Pure.Hostile

open Tape Balance

variable {n s : Nat}

theorem twice_inputs (h : 3 ≤ n) : n+2+n ≤ 2^n :=
  Nat.le.rec (motive := fun a _ => a+2+a ≤ 2^a) (Nat.le_refl _)
    (fun {a} ge ih =>
      have two : 2 ≤ 2^a := Nat.le_trans (Nat.le_succ 2) <| Nat.le_trans ge
        (Nat.le_of_succ_le (Catalogue.high_enough a))
      have eq : a+1+2+(a+1) = a+2+a+2 := congrArg Nat.succ (Nat.succ_add (a+2) a)
      Nat.le_trans (Nat.le_of_eq eq) <| Nat.le_trans (Nat.add_le_add ih two)
        (Nat.le_of_eq (Nat.mul_two _).symm)) h

theorem pins_count (w : Nat) : (initial w).length = w+2+w :=
  (append_size _ _).trans <| add_eq
    (congrArg (·+2) ((mapped_length _ _).trans (positions_length w)))
    ((mapped_length _ _).trans (positions_length w))

theorem enough_pins (h : 3 ≤ n) (room : s ≤ 2^n) :
    (initial (n+s)).length + s ≤ 2^(n+2) :=
  have count : (initial (n+s)).length = n+2+n+(s+s) :=
    (pins_count _).trans <| (add_eq (Nat.add_right_comm _ _ _) rfl).trans
      (Vote.sum_grid _ _ _ _)
  have wide : n+2+n+s ≤ 2^(n+1) :=
    Nat.le_trans (Nat.add_le_add (twice_inputs h) room) (Nat.le_of_eq (Nat.mul_two _).symm)
  have last : s+s ≤ 2^(n+1) :=
    Nat.le_trans (Nat.add_le_add room room) (Nat.le_of_eq (Nat.mul_two _).symm)
  have eq : (initial (n+s)).length + s = n+2+n+s + (s+s) :=
    (add_eq count rfl).trans (Nat.add_right_comm _ _ _)
  Nat.le_trans (Nat.le_of_eq eq) <| Nat.le_trans (Nat.add_le_add wide last)
    (Nat.le_of_eq (Nat.mul_two _).symm)

theorem catalogue_bound (h : 3 ≤ n) (room : s ≤ 2^n) :
    (tests n s s).length * 2 ≤ 2^Catalogue.ceiling n s :=
  Nat.mul_le_mul_right 2 <| Nat.le_trans (Nat.le_of_eq (mapped_length _ _))
    (Catalogue.local_bound _ (enough_pins h room))

def Prepared (n : Nat) :=
  3 ≤ n ∧ Enough n (rate n+rate n) (turns n)

theorem ready : ∃ m, ∀ n, m ≤ n → Prepared n :=
  room_eventually.elim fun m room =>
    ⟨3+m, fun n ge =>
      ⟨Nat.le_trans (Nat.le_add_right _ _) ge,
       room n (Nat.le_trans (Nat.le_add_left _ _) ge)⟩⟩

theorem accommodates {S : Nat → Nat} (size : Poly S) :
    ∃ m, ∀ n, m ≤ n → Prepared n ∧ turns n*S n ≤ budget n :=
  ready.elim fun a prep => (many size).elim fun b fit =>
    ⟨a+b, fun n ge =>
      ⟨prep n (Nat.le_trans (Nat.le_add_right _ _) ge),
       (optimal (fit n (Nat.le_trans (Nat.le_add_left _ _) ge) _ (Nat.le_refl _))).1⟩⟩

theorem covers_big {Q S : Nat → Nat} (len : Poly Q) (size : Poly S) :
    ∃ m, ∀ n, m ≤ n → Prepared n ∧
      ∀ q, q ≤ turns n*Q n → ∀ p : Program (Fin (n+q)), p.size ≤ turns n*S n →
        ∀ f : Word n → Prop, Checks p f → Listed n (budget n) (budget n) f :=
  (accommodates (len.add ((Poly.constant 2).mul size))).elim fun a enough =>
    ⟨a, fun n ge =>
      have avail := enough n ge
      have cap : turns n * Q n + turns n * (2*S n) ≤ budget n :=
        Nat.le_trans (Nat.le_of_eq (Nat.mul_add _ _ _).symm) avail.2
      ⟨avail.1, fun _ width p cost _ spec =>
        verified (Nat.le_trans width (Nat.le_trans (Nat.le_add_right _ _) cap)) p spec <|
          Nat.le_trans (Nat.mul_le_mul_left 2 cost) <|
            Nat.le_trans (Nat.le_of_eq (Vote.swap_left _ _ _))
              (Nat.le_trans (Nat.le_add_left _ _) cap)⟩⟩

theorem covers_np {F : Family} (h : InNP F) :
    ∃ m, ∀ n, m ≤ n → Prepared n ∧ Listed n (budget n) (budget n) (F n) :=
  h.elim fun _ hv => hv.elim fun q hq =>
    (p_subset_small hq.1).elim fun _ size =>
      (covers_big hq.2.1 (size.1.compose (Poly.variableN.add hq.2.1))).elim fun m cap =>
        ⟨m, fun n ge =>
          (size.2 (n+q n)).elim fun p hp =>
            have checks : Checks p (F n) := fun x =>
              (hq.2.2 n x).trans
                ⟨fun yes => yes.elim fun y hy => ⟨y, (hp.2 _).mp hy⟩,
                 fun yes => yes.elim fun y hy => ⟨y, (hp.2 _).mpr hy⟩⟩
            have wide : ∀ t, t ≤ turns n*t := fun t =>
              Nat.le_mul_of_pos_left t (Nat.zero_lt_succ _)
            ⟨(cap n ge).1, (cap n ge).2 (q n) (wide _) p (Nat.le_trans hp.1 (wide _))
              _ checks⟩⟩

end PNP.Pure.Hostile

#print axioms PNP.Pure.Hostile.twice_inputs
#print axioms PNP.Pure.Hostile.pins_count
#print axioms PNP.Pure.Hostile.enough_pins
#print axioms PNP.Pure.Hostile.catalogue_bound
#print axioms PNP.Pure.Hostile.ready
#print axioms PNP.Pure.Hostile.accommodates
#print axioms PNP.Pure.Hostile.covers_big
#print axioms PNP.Pure.Hostile.covers_np
