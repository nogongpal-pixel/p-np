import PNP.PureExPadVisit

/-!
# Resetting the two length tracks after a doubling

During the backward scan, exactly the cells strictly to the left of the
head retain their old marks. The payload, raw input and outer input
position are unchanged by the reset.
-/

namespace PNP.Pure.Tape.Pad.ExPad

open PNP.Pure.Tape.Pad.Prefix

variable {Q Γ : Type} {d n : Nat}

def mixed (u v : Nat → Symbol Γ) (k i : Nat) :=
  if i < k then u i else v i

theorem mixed_at (u v : Nat → Symbol Γ) (k : Nat) : mixed u v k k = v k :=
  ite_eq_right (Nat.lt_irrefl _)

theorem mixed_away (u v : Nat → Symbol Γ) (k j : Nat) (ne : j ≠ k) :
    mixed u v (k+1) j = mixed u v k j := by
  rcases Nat.lt_or_ge j k with lt | ge
  · exact (show mixed u v (k+1) j = u j from ite_eq_left (Nat.lt_succ_of_lt lt)).trans
      (ite_eq_left lt).symm
  · have more := (Nat.lt_or_eq_of_le ge).elim id (fun eq => (ne eq.symm).elim)
    exact (show mixed u v (k+1) j = v j from ite_eq_right (Nat.not_lt_of_ge more)).trans
      (ite_eq_right (Nat.not_lt_of_ge ge)).symm

variable (M : Machine Q Γ) (mark : Option Bool → Γ) (hd : 0 < d)

theorem sweep (u v : Nat → Symbol Γ) (origin : ∀ k, (v k).origin = first k)
    (update : ∀ k, renew (u k) = v k) :
    ∀ k, Walk (wrapper M mark hd) .reset k (mixed u v k)
      (.inspect (beginIndex hd)) 0 v (resetTime k)
  | 0 =>
    have here : (mixed u v 0 0).origin = true :=
      (congrArg Symbol.origin (mixed_at _ _ _)).trans (origin 0)
    have stop : Walk (wrapper M mark hd) .reset 0 (mixed u v 0)
        (.inspect (beginIndex hd)) 0 (mixed u v 0) 1 :=
      Walk.pass (d := .stay) (ite_eq_left here)
    stop.change (fun _ => ite_eq_right (Nat.not_lt_zero _))
  | k+1 =>
    have away : (mixed u v (k+1) (k+1)).origin = false :=
      (congrArg Symbol.origin (mixed_at _ _ _)).trans
        ((origin _).trans (later (Nat.ne_of_gt (Nat.zero_lt_succ _))))
    have left : Walk (wrapper M mark hd) .reset (k+1) (mixed u v (k+1))
        .erase k (mixed u v (k+1)) 1 :=
      Walk.pass (d := .left) (ite_eq_right (negative away))
    have cellEq : renew (mixed u v (k+1) k) = mixed u v k k :=
      (congrArg renew (show mixed u v (k+1) k = u k from ite_eq_left (Nat.lt_succ_self _))).trans
        ((update k).trans (mixed_at _ _ _).symm)
    have clean : Walk (wrapper M mark hd) .erase k (mixed u v (k+1))
        .reset k (mixed u v k) 1 :=
      Walk.write (d := .stay)
        (congrArg (fun z => Instruction.mk Mode.reset z Move.stay) cellEq) (mixed_away _ _ _)
    ((left.follow clean).follow (sweep u v origin update k)).weaken
      (Nat.le_of_eq (Nat.add_comm (1+1) (resetTime k)))

variable (x : Word n) (a i w : Nat)

theorem renewed (k : Nat) :
    renew (layout M mark x a i a w k) = layout M mark x w i n w k :=
  congrArg (fun b => cell M mark (letter x k) (first k) (flag w k) (flag i k) b (flag w k))
    (input_flag x k)

theorem untouched (ha : a ≤ w) (hn : n ≤ w) (k : Nat) :
    layout M mark x a i a w k =
      mixed (layout M mark x a i a w) (layout M mark x w i n w) w k := by
  rcases Nat.lt_or_ge k w with lt | ge
  · exact (ite_eq_left lt).symm
  · have bound := (off (Nat.le_trans ha ge)).trans (off ge).symm
    have inner := (off (Nat.le_trans ha ge)).trans (off (Nat.le_trans hn ge)).symm
    let make := fun b j => cell M mark (letter x k) (first k) b (flag i k) j (flag w k)
    have eq := congr (congrArg make bound) inner
    exact eq.trans (ite_eq_right (Nat.not_lt_of_ge ge)).symm

theorem close_copy (ha : a ≤ w) (hn : n ≤ w) :
    Walk (wrapper M mark hd) .duplicate 0 (layout M mark x a i a w)
      (.inspect (beginIndex hd)) 0 (layout M mark x w i n w) (closeTime w) := by
  let u := layout M mark x a i a w
  let v := layout M mark x w i n w
  have scan : Walk (wrapper M mark hd) .duplicate 0 u .duplicate w u w := by
    apply Walk.right
    intro k hk
    rcases Nat.lt_or_ge k a with lt | ge
    · exact ite_eq_left (on lt)
    · exact Eq.trans (check_no (off ge) (off ge)) (ite_eq_left (on hk))
  have last : go M mark hd .duplicate (u w) = ⟨.reset,u w,.stay⟩ :=
    Eq.trans (check_no (off ha) (off ha)) (ite_eq_right (negative (off (Nat.le_refl w))))
  have ready := (scan.follow (Walk.pass (d := .stay) last)).change (untouched M mark x a i w ha hn)
  exact ready.follow (sweep M mark hd u v (fun _ => rfl) (renewed M mark x a i w) w)

end PNP.Pure.Tape.Pad.ExPad

#print axioms PNP.Pure.Tape.Pad.ExPad.mixed_at
#print axioms PNP.Pure.Tape.Pad.ExPad.mixed_away
#print axioms PNP.Pure.Tape.Pad.ExPad.sweep
#print axioms PNP.Pure.Tape.Pad.ExPad.renewed
#print axioms PNP.Pure.Tape.Pad.ExPad.untouched
#print axioms PNP.Pure.Tape.Pad.ExPad.close_copy
