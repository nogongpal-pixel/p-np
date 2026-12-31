import PNP.PurePeakThin

/-!
# A sparse projection with the same marked input pins

The total length specifies the main word length and a lower cut
B. The accepted arity n must satisfy B ≤ 2^n < B+B.
No two arities can meet these conditions at once.
-/

namespace PNP.Pure.Tape.Peak.Slices

open TraceBound Universal Lift

variable {N n m s t i j k a b p L R I : Nat}
variable {Q Γ : Type} {M : Machine Q Γ} {T : Nat → Nat} {z : Word N}

def Range (b t : Nat) := b ≤ t ∧ ¬b+b ≤ t

def Seen (z : Word N) (a b n t p L : Nat) :=
  Thin z a n ∧ Range b t ∧ n ≤ L ∧ t ≤ L ∧
    Binary.Good z (LengthCode.base p L) L ∧ Single z p L n t

def limit : Family := fun N z =>
  ∃ a, a ≤ N ∧ ∃ b, b ≤ N ∧ ∃ k, k ≤ N ∧
    LengthCode.pair a (LengthCode.pair b k) = N ∧
    ∃ n, n ≤ N ∧ ∃ t, t ≤ N ∧ ∃ p, p ≤ N ∧ ∃ L, L ≤ N ∧ Seen z a b n t p L

def saving (M : Machine Q Γ) (T : Nat → Nat) : Family :=
  fun l x => valid M T l x ∧ limit l x

def scale (N b k : Nat) := LengthCode.room N (LengthCode.pair b k)

theorem scale_ge (N b k : Nat) : k ≤ scale N b k :=
  Nat.le_trans (LengthCode.right_le _ _) (LengthCode.fits _ _)

open Cursor

theorem seen_form {A : Type} {C : Ctx A} {d b' h u f g : A → Nat}
    (e : Var C d) (b : Var C b') (n : Var C h) (t : Var C u)
    (p : Var C f) (l : Var C g) :
    Holds C (fun _ z v => Seen z (d v) (b' v) (h v) (u v) (f v) (g v)) := by
  have range := (b.le t).and (((b.expr.add b.expr).le t).not)
  have good := Binary.good_holds (LengthCode.base_expr p.expr l.expr) l
  exact (thin_form e n).and (range.and ((n.le l).and ((t.le l).and
    (good.and (single_form p l n t)))))

theorem limit_p : InP limit := by
  apply Holds.closed
  unfold limit
  apply some_pos
  apply some_pos
  apply some_pos
  have e := (current emptyCtx).prev.prev
  have b := (current emptyCtx.more).prev
  have k := current emptyCtx.more.more
  apply (LengthCode.pair_expr e.expr (LengthCode.pair_expr b.expr k.expr)).endAt.and
  apply some_pos
  apply some_pos
  apply some_pos
  apply some_pos
  have n := (current emptyCtx.more.more.more).prev.prev.prev
  have t := (current emptyCtx.more.more.more.more).prev.prev
  have p := (current emptyCtx.more.more.more.more.more).prev
  have l := current emptyCtx.more.more.more.more.more.more
  exact seen_form e.prev.prev.prev.prev b.prev.prev.prev.prev n t p l

theorem saving_p (M : Machine Q Γ) (clock : Poly T) : InP (saving M T) :=
  Pruning.both (valid_p M T clock) limit_p

theorem limit_iff {z : Word (N+scale N b k)} : limit _ z ↔
    (∃ n t p L, L ≤ N+scale N b k ∧ p ≤ N+scale N b k ∧ Seen z N b n t p L) := by
  constructor
  · rintro ⟨a,_,d,_,j,_,eq,n,_,t,_,p,hp,L,hL,yes⟩
    have pair := LengthCode.unpair (d := LengthCode.pair b k) (c := N) eq
    have x := pair.1
    have y := (LengthCode.unpair pair.2).1
    subst a
    subst d
    exact ⟨n,t,p,L,hL,hp,yes⟩
  · rintro ⟨n,t,p,L,hl,hp,yes⟩
    have le := LengthCode.right_le N (LengthCode.pair b k)
    exact ⟨N,LengthCode.left_le _ _,b,Nat.le_trans (LengthCode.left_le _ _) le,k,
      Nat.le_trans (LengthCode.right_le _ _) le,rfl,n,Nat.le_trans yes.2.2.1 hl,t,
      Nat.le_trans yes.2.2.2.1 hl,p,hp,L,hl,yes⟩

theorem only_thin {w : Word (scale N b k)} (h : limit _ (append z w)) :
    ∃ n, Range b (2^n) ∧ Thin z N n := by
  obtain ⟨n,t,p,L,_,_,thin,inRange,hn,ht,good,mark⟩ := limit_iff.mp h
  have e := (single_iff good hn ht).mp mark
  subst t
  exact ⟨n,inRange,thin.change fun _ hi => (stream_left z w hi).symm⟩

end PNP.Pure.Tape.Peak.Slices

#print axioms PNP.Pure.Tape.Peak.Slices.scale_ge
#print axioms PNP.Pure.Tape.Peak.Slices.seen_form
#print axioms PNP.Pure.Tape.Peak.Slices.limit_p
#print axioms PNP.Pure.Tape.Peak.Slices.saving_p
#print axioms PNP.Pure.Tape.Peak.Slices.limit_iff
#print axioms PNP.Pure.Tape.Peak.Slices.only_thin
