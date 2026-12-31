import PNP.PureBranchView

/-!
# The selector and the unused last certificate bit

On input length n+1 the joined language reads a selector followed by
a word of length n. It has n+1 certificate bits. Removing the first and
last bits of their concatenation gives the selected verifier a word of
length n+n. Both removals are defined on the empty word as well.
-/

namespace PNP.Pure.Tape.Branch

open PNP.Pure.Tape.Lift

variable {n m : Nat} {V W : Family}

def lead (b : Bool) (x : Word n) : Lift.Stream
  | 0 => b
  | i+1 => stream x i

def prepend (b : Bool) (x : Word n) : Word (n+1) := takeWord (lead b x) _

def tail (x : Word n) : Word n.pred := takeWord (fun i => stream x (i+1)) _

def short (x : Word n) : Word n.pred := takeWord (stream x) _

def trimmed (V : Family) : Family := fun n x => V n.pred (short x)

def pick (V W : Family) : Family :=
  fun n x => (if stream x 0 then W else V) n.pred (tail x)

def verify (V W : Family) := pick (trimmed V) (trimmed W)

def together (V W : Family) : Family :=
  fun n x => ∃ y : Word n, verify V W (n+n) (append x y)

theorem agrees (check : InP V) {x y : Word n} (same : Same x y) : V n x ↔ V n y := by
  obtain ⟨Q,Γ,A,T,_,ok⟩ := check
  exact (ok n x).2.trans ((bit_congr (result_eq A same _)).trans (ok n y).2.symm)

theorem respects (check : InP V) (x : Word n) (y : Word m) (len : n = m)
    (read : ∀ i, i < m → stream x i = stream y i) : V n x ↔ V m y := by
  subst m
  exact agrees check fun i =>
    (in_word x i.isLt).symm.trans ((read i.val i.isLt).trans (in_word y i.isLt))

theorem leading (b : Bool) (x : Word n) (z : Word m) :
    stream (append (prepend b x) z) 0 = b :=
  (stream_left _ _ (Nat.zero_lt_succ _)).trans (in_word _ (Nat.zero_lt_succ _))

theorem middle_length (n : Nat) : ((n+1)+(n+1)).pred.pred = n+n :=
  congrArg Nat.pred (Nat.succ_add n n)

theorem interior (b : Bool) (x : Word n) (z : Word (n+1)) (i : Nat) (low : i < n+n) :
    stream (short (tail (append (prepend b x) z))) i =
      stream (append x (initWord z)) i := by
  let u := append (prepend b x) z
  have room := Nat.lt_of_lt_of_eq low (middle_length n).symm
  have enough := Nat.lt_of_lt_of_le room (Nat.pred_le _)
  refine (in_word (short (tail u)) room).trans ((in_word (tail u) enough).trans ?_)
  change stream u (i+1) = _
  rcases Nat.lt_or_ge i n with before | after
  · have inside := Nat.succ_lt_succ before
    exact (stream_left (prepend b x) z inside).trans
      ((in_word (prepend b x) inside).trans (stream_left x (initWord z) before).symm)
  · obtain ⟨j,eq⟩ := difference after
    have less := Nat.lt_of_add_lt_add_left (Nat.lt_of_le_of_lt (Nat.le_of_eq eq.symm) low)
    have lt := Nat.lt_succ_of_lt less
    rw [eq]
    exact (congrArg (stream u) (Nat.succ_add n j).symm).trans
      ((stream_right (prepend b x) z lt).trans ((in_word z lt).trans
        ((in_word (initWord z) less).symm.trans (stream_right x (initWord z) less).symm)))

theorem selected (hv : InP V) (hw : InP W) (b : Bool) (x : Word n) (z : Word (n+1)) :
    verify V W (n+1+(n+1)) (append (prepend b x) z) ↔
      (if b then W else V) (n+n) (append x (initWord z)) := by
  unfold verify pick
  rw [leading]
  cases b with
  | false => exact respects hv _ _ (middle_length n) (interior false x z)
  | true => exact respects hw _ _ (middle_length n) (interior true x z)

theorem together_iff (hv : InP V) (hw : InP W) (b : Bool) (x : Word n) :
    together V W (n+1) (prepend b x) ↔
      ∃ y : Word n, (if b then W else V) (n+n) (append x y) := by
  constructor
  · intro h
    obtain ⟨z,ok⟩ := h
    exact ⟨initWord z,(selected hv hw b x z).mp ok⟩
  · intro h
    obtain ⟨y,ok⟩ := h
    have check : InP (if b then W else V) := by cases b <;> assumption
    have same : Same (initWord (snoc y false)) y := fun i => snoc_start y false i.val i.isLt
    have word := same_append (x := x) (x' := x) (fun _ => rfl) same
    exact ⟨snoc y false,(selected hv hw b x _).mpr ((agrees check word).mpr ok)⟩

end PNP.Pure.Tape.Branch

#print axioms PNP.Pure.Tape.Branch.agrees
#print axioms PNP.Pure.Tape.Branch.respects
#print axioms PNP.Pure.Tape.Branch.leading
#print axioms PNP.Pure.Tape.Branch.middle_length
#print axioms PNP.Pure.Tape.Branch.interior
#print axioms PNP.Pure.Tape.Branch.selected
#print axioms PNP.Pure.Tape.Branch.together_iff
