import PNP.PureBranchInsert

/-!
# Pulling a decision problem back along a fixed word prefix

Each induction step takes the last bit of the fixed prefix and uses
the single-bit insertion construction. The two word lengths need only
be arithmetically equal, and the readouts agree pointwise.
-/

namespace PNP.Pure.Tape.Universal

open PNP.Pure.Tape.Lift

theorem prefix_step {h n : Nat} (pre : Word (h+1)) (x : Word n)
    (i : Nat) (low : i < h+(n+1)) :
    stream (append pre x) i =
      stream (append (initWord pre) (Branch.prepend (pre (last h)) x)) i := by
  let y := Branch.prepend (pre (last h)) x
  rcases Nat.lt_or_ge i h with early | late
  · have inside := Nat.lt_succ_of_lt early
    exact (stream_left pre x inside).trans ((in_word pre inside).trans
      ((stream_left (initWord pre) y early).trans (in_word _ early)).symm)
  · obtain ⟨j,rfl⟩ := difference late
    have bound := Nat.lt_of_add_lt_add_left low
    refine Eq.trans ?_ ((stream_right (initWord pre) y bound).trans (in_word _ bound)).symm
    cases j with
    | zero =>
      exact (stream_left pre x (Nat.lt_succ_self h)).trans (in_word pre (Nat.lt_succ_self h))
    | succ j =>
      exact (congrArg (stream (append pre x)) (Nat.succ_add h j).symm).trans
        (stream_right pre x (Nat.lt_of_succ_lt_succ bound))

theorem prefix_p (h : Nat) (pre : Word h) {F : Family} (check : InP F) :
    InP (fun n x => F (h+n) (append pre x)) := by
  induction h with
  | zero =>
    apply Branch.transfer check
    intro n x
    exact Branch.respects check (append pre x) x (Nat.zero_add n) fun i low =>
      (congrArg (stream (append pre x)) (Nat.zero_add i).symm).trans
        (stream_right pre x low)
  | succ h ih =>
    apply Branch.transfer (Branch.Edit.prepend_p (ih (initWord pre)) (pre (last h)))
    intro n x
    exact Branch.respects check (append pre x)
      (append (initWord pre) (Branch.prepend (pre (last h)) x))
      (Nat.succ_add h n) (prefix_step pre x)


end PNP.Pure.Tape.Universal

#print axioms PNP.Pure.Tape.Universal.prefix_step
#print axioms PNP.Pure.Tape.Universal.prefix_p
