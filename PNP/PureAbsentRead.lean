import PNP.PureAbsentTest

/-!
# On packed inputs the witness checks exactly the requested failure
-/

namespace PNP.Pure.Tape.TraceBound.Absent

open Universal Cursor

variable {L R N m n : Nat} {z : Word N}


theorem divide (lo : 12*n ≤ m) (hi : ¬12*(n+1) ≤ m) : n = m/12 := by
  have pos : 0 < 12 := Nat.zero_lt_succ 11
  exact Nat.le_antisymm ((Pad.ExPad.div_iff pos).mpr lo)
    (Nat.le_of_not_lt fun gt => hi ((Pad.ExPad.div_iff pos).mp gt))

theorem valid_iff (r : Nat) (size : L + extra L = N)
    (hr : r ≤ N) (hm : m ≤ N) (gap : GapOK z r m) :
    valid r N z ↔ (¬6 ≤ m) ∨ Unmarked z L r (m/12) := by
  constructor
  · rintro ⟨k,_,a,_,j,_,i,_,bound,equal,read,lo,hi,fail⟩
    have one := split_unique extra_poly (bound.trans size.symm)
    subst k
    subst a
    have same := gap_unique read gap
    subst j
    have eq := divide lo hi
    subst i
    exact fail
  · intro fail
    have h := Pad.ExPad.div_bounds (Nat.zero_lt_succ 11) m
    have small := Nat.le_trans (Nat.le_add_right L (extra L)) (Nat.le_of_eq size)
    have dm := Nat.le_trans (Nat.le_mul_of_pos_left (m/12) (Nat.zero_lt_succ 11)) h.1
    exact ⟨L,small,r,hr,m,hm,m/12,Nat.le_trans dm hm,size,rfl,gap,h.1,
      Nat.not_le_of_gt h.2,fail⟩

variable {Q Γ : Type} {M : Machine Q Γ}

theorem on_pack (M : Machine Q Γ) (R : Nat) (y : Word m)
    (f : Word (extra (packLength R m (2^m)))) :
    valid R _ (append (pack R (Index.describe M) y (2^m)) f) ↔
      (¬6 ≤ m) ∨ Unmarked (append (pack R (Index.describe M) y (2^m)) f)
        (packLength R m (2^m)) R (m/12) := by
  have base : m ≤ packLength R m (2^m) :=
    Nat.le_trans (Nat.le_add_right _ _) (pack_bound _ _ _)
  have gap := pack_gap_ok (m := 2^m) R (Index.describe M) y f (Nat.pow_pos (Nat.zero_lt_succ 1))
  exact valid_iff R rfl (Nat.le_trans (radius_bound _ _ _) (Nat.le_add_right _ _))
    (Nat.le_trans base (Nat.le_add_right _ _)) gap

theorem negative_iff (legal : Legal M R) (y : Word m) :
    negative R _ (pack R (Index.describe M) y (2^m)) ↔
      (¬6 ≤ m) ∨ ¬Raw M R m y := by
  rcases Nat.lt_or_ge m 6 with short | long
  · have no := Nat.not_le_of_gt short
    exact ⟨fun _ => .inl no,
      fun _ => ⟨fun _ => false,(on_pack M R y _).mpr (.inl no)⟩⟩
  · constructor
    · rintro ⟨f,ok⟩
      rcases (on_pack M R y f).mp ok with short | bad
      · exact .inl short
      · exact .inr ((Actual.missing_iff legal y long).mp ⟨f,bad⟩)
    · rintro (no|no)
      · exact (no long).elim
      · obtain ⟨f,h⟩ := (Actual.missing_iff legal y long).mpr no
        exact ⟨f,(on_pack M R y f).mpr (.inr h)⟩

def trim (M : Machine Q Γ) (R : Nat) : Family :=
  fun m y => 6 ≤ m ∧ Raw M R m y

theorem trim_iff (legal : Legal M R) (y : Word m) :
    trim M R m y ↔ ¬negative R _ (pack R (Index.describe M) y (2^m)) := by
  constructor
  · rintro ⟨long,yes⟩ bad
    exact ((negative_iff legal y).mp bad).elim (fun no => no long) (fun no => no yes)
  · intro h
    have no := fun lost => h ((negative_iff legal y).mpr lost)
    refine ⟨Nat.le_of_not_lt (fun short => no (.inl (Nat.not_le_of_gt short))),?_⟩
    cases Bool.decEq (readRecord M (standard (code M R) (m/12)) (m/12) y) true with
    | isTrue yes => exact yes
    | isFalse bad => exact (no (.inr bad)).elim

theorem trimmed_in_e (legal : Legal M R) (quick : InP (negative R)) :
    InE (trim M R) := by
  have padded := prefix_p (headSize R) (code M R) (complement_p quick)
  exact (in_e_of_padded padded).change (fun _ y => trim_iff legal y)

end PNP.Pure.Tape.TraceBound.Absent

#print axioms PNP.Pure.Tape.TraceBound.Absent.divide
#print axioms PNP.Pure.Tape.TraceBound.Absent.valid_iff
#print axioms PNP.Pure.Tape.TraceBound.Absent.on_pack
#print axioms PNP.Pure.Tape.TraceBound.Absent.negative_iff
#print axioms PNP.Pure.Tape.TraceBound.Absent.trim_iff
#print axioms PNP.Pure.Tape.TraceBound.Absent.trimmed_in_e
