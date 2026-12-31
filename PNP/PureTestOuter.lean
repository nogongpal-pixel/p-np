import PNP.PureTestBoundary

/-!
# A common circuit description for every reply

The first certificate is arbitrary. Taking its zero extension produces
one function T for all possible inner words. Agreement is needed only
inside the window reserved for the description.
-/

namespace PNP.Pure.Tape.TraceBound.Test

open Universal Lift

variable {N A U n s R : Nat} {z : Word N} {w : Word A} {x : Word n}

variable {f : Word (outer A)} {y : Word (inner (total A))}

def bundle (w : Word A) (f : Word (outer A)) (y : Word (inner (total A))) :=
  append (append w f) y

theorem transcript (w : Word A) (f : Word (outer A)) (y : Word (inner (total A)))
    (size : Gate.tableSize n s ≤ outer A) :
    Gate.Writes (bundle w f y) A (Gate.tableSize n s) (stream f) :=
  fun _ hi =>
    have le := Nat.lt_of_lt_of_le hi size
    (stream_left _ _ (Nat.add_lt_add_left le A)).trans (stream_right w f le)

theorem clean_iff (w : Word A) (f : Word (outer A)) (y : Word (inner (total A))) :
    clean _ (bundle w f y) ↔
      ∃ n s R, Shape w A n s R ∧ Gate.Design n s (stream f) ∧
        Demand (bundle w f y) A (total A) n s R := by
  have pre : Front w (bundle w f y) := initial w f y
  have place : Place (bundle w f y) A (total A) := standard_place _ _ _
  constructor
  · rintro ⟨a,_,u,_,n,_,s,_,R,_,pos,h,ok,reply⟩
    obtain ⟨ea,eu⟩ := place_unique pos place
    subst a u
    exact ⟨n,s,R,h.transfer (fun _ hi => (pre _ hi).symm),
      (transcript w f y (room_outer h.sizes.1 h.sizes.2.1)).valid.mp ok,reply⟩

  · rintro ⟨n,s,R,h,ok,reply⟩
    have field : total A ≤ total A + inner (total A) := Nat.le_add_right _ _
    have orig := Nat.le_trans (Nat.le_add_right A (outer A)) field
    have fits := h.sizes
    have hn := Nat.le_trans fits.1 orig
    exact ⟨A,orig,total A,field,n,hn,s,Nat.le_trans fits.2.1 orig,
      R,Nat.le_trans fits.2.2 hn,place,h.transfer pre,
      (transcript w f y (room_outer fits.1 fits.2.1)).valid.mpr ok,reply⟩

theorem stable (h : ¬ ¬clean N z) : clean N z := by
  obtain ⟨Q,Γ,M,t,_,ok⟩ := clean_p
  by_cases eq : M.result z (t N) = true
  · exact (ok N z).2.mpr eq
  · exact (h fun pass => eq ((ok N z).2.mp pass)).elim

theorem all_iff (w : Word A) (f : Word (outer A)) :
    ¬ bad _ (append w f) ↔
      ∃ n s R, Shape w A n s R ∧ Gate.Design n s (stream f) ∧
        ∀ y, Demand (bundle w f y) A (total A) n s R := by
  constructor
  · intro no
    have pass : ∀ y, clean _ (bundle w f y) :=
      fun y => stable fun fail => no ⟨y,fail⟩
    let zero : Word (inner (total A)) := fun _ => false
    obtain ⟨n,s,R,h,design,_⟩ := (clean_iff w f zero).mp (pass zero)
    refine ⟨n,s,R,h,design,fun y => ?_⟩
    obtain ⟨m,i,j,g,_,ok⟩ := (clean_iff w f y).mp (pass y)
    obtain ⟨e₁,e₂,e₃⟩ := g.unique h
    subst m i j
    exact ok
  · rintro ⟨n,s,R,h,ok,passes⟩ ⟨y,fail⟩
    exact fail ((clean_iff _ _ y).mpr ⟨n,s,R,h,ok,passes y⟩)

end PNP.Pure.Tape.TraceBound.Test

#print axioms PNP.Pure.Tape.TraceBound.Test.transcript
#print axioms PNP.Pure.Tape.TraceBound.Test.clean_iff
#print axioms PNP.Pure.Tape.TraceBound.Test.stable
#print axioms PNP.Pure.Tape.TraceBound.Test.all_iff
